//! Parsing and validation of top-level SMT-LIB2 commands.

use std::fmt;

/// Rejection reason when validating or splitting an SMT-LIB2 script.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ScriptError {
    #[error("missing top-level (check-sat)")]
    MissingCheckSat,
    #[error("multiple top-level (check-sat) commands")]
    MultipleCheckSat,
    #[error("(check-sat) must be the final top-level command")]
    TrailingCommands,
    #[error("(check-sat) takes no arguments")]
    MalformedCheckSat,
    #[error("forbidden top-level command: {0}")]
    ForbiddenCommand(String),
    #[error("invalid SMT-LIB2 syntax: {0}")]
    Syntax(&'static str),
}

/// A CLI script split into its optional leading `set-logic` and the body before `(check-sat)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CliScript<'a> {
    pub logic: Option<&'a str>,
    pub body: &'a str,
}

impl<'a> CliScript<'a> {
    /// Splits a CLI script ending in a single `(check-sat)`. `set-logic` may only come first.
    pub fn parse(script: &'a str) -> Result<Self, ScriptError> {
        let mut logic = None;
        let mut body_start = 0;
        let mut check_sat = None;

        for (index, cmd) in Scanner::new(script).enumerate() {
            let cmd = cmd?;
            if check_sat.is_some() {
                return Err(if cmd.head == Head::CheckSat {
                    ScriptError::MultipleCheckSat
                } else {
                    ScriptError::TrailingCommands
                });
            }

            match cmd.head {
                Head::SetLogic if index == 0 => {
                    logic = Some(cmd.args);
                    body_start = cmd.end;
                }
                Head::CheckSat if cmd.args.is_empty() => check_sat = Some(cmd.start),
                Head::CheckSat => return Err(ScriptError::MalformedCheckSat),
                Head::Body(_) => {}
                head @ (Head::SetLogic | Head::Other(_)) => {
                    return Err(ScriptError::ForbiddenCommand(head.to_string()));
                }
            }
        }

        let end = check_sat.ok_or(ScriptError::MissingCheckSat)?;
        Ok(Self {
            logic,
            body: &script[body_start..end],
        })
    }
}

/// Splits a CLI script using [`CliScript::parse`].
pub fn split_cli_script(script: &str) -> Result<CliScript<'_>, ScriptError> {
    CliScript::parse(script)
}

pub(super) fn validate_body(body: &str) -> Result<(), ScriptError> {
    Scanner::new(body).try_for_each(|cmd| match cmd?.head {
        Head::Body(_) => Ok(()),
        head => Err(ScriptError::ForbiddenCommand(head.to_string())),
    })
}

struct TopCommand<'a> {
    start: usize,
    end: usize,
    head: Head<'a>,
    /// Trimmed text between the head and the closing parenthesis.
    args: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Head<'a> {
    SetLogic,
    CheckSat,
    /// Declarations, definitions, assert and set-info. Z3 silently ignores or resets on others.
    Body(&'a str),
    Other(&'a str),
}

impl<'a> Head<'a> {
    fn parse(name: &'a str) -> Self {
        match name {
            "set-logic" => Head::SetLogic,
            "check-sat" => Head::CheckSat,
            "assert" | "declare-const" | "declare-datatype" | "declare-datatypes"
            | "declare-fun" | "declare-sort" | "define-const" | "define-fun" | "define-fun-rec"
            | "define-funs-rec" | "define-sort" | "set-info" => Head::Body(name),
            _ => Head::Other(name),
        }
    }
}

impl fmt::Display for Head<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Head::SetLogic => "set-logic",
            Head::CheckSat => "check-sat",
            Head::Body(name) | Head::Other(name) => name,
        })
    }
}

/// Yields each top-level command in order. Stops after the first error.
struct Scanner<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> Scanner<'a> {
    fn new(text: &'a str) -> Self {
        Self { text, pos: 0 }
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.pos).copied()
    }

    fn skip_ws_and_comments(&mut self) {
        while let Some(b) = self.peek() {
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b';' => {
                    while self.peek().is_some_and(|b| b != b'\n') {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    /// Advances past the string literal, quoted symbol or atom at the cursor.
    fn token(&mut self) -> Result<(), ScriptError> {
        match self.peek() {
            Some(b'"') => {
                self.pos += 1;
                loop {
                    match self.peek() {
                        None => return Err(ScriptError::Syntax("unterminated string literal")),
                        Some(b'"') if self.text.as_bytes().get(self.pos + 1) == Some(&b'"') => {
                            self.pos += 2
                        }
                        Some(b'"') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        Some(_) => self.pos += 1,
                    }
                }
            }
            Some(b'|') => {
                self.pos += 1;
                loop {
                    match self.peek() {
                        None => return Err(ScriptError::Syntax("unterminated quoted symbol")),
                        // SMT-LIB 2.6 forbids it, while Z3 reads it as an escape.
                        Some(b'\\') => {
                            return Err(ScriptError::Syntax("backslash in quoted symbol"));
                        }
                        Some(b'|') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        Some(_) => self.pos += 1,
                    }
                }
            }
            _ => {
                while self.peek().is_some_and(|b| !is_delimiter(b)) {
                    self.pos += 1;
                }
                Ok(())
            }
        }
    }

    fn command(&mut self) -> Result<TopCommand<'a>, ScriptError> {
        let text = self.text;
        let start = self.pos;
        if self.peek() != Some(b'(') {
            return Err(ScriptError::Syntax("top-level item must be a command list"));
        }
        self.pos += 1;
        self.skip_ws_and_comments();
        let head_start = self.pos;
        self.token()?;
        let head_end = self.pos;
        if head_end == head_start {
            return Err(ScriptError::Syntax("command head must be a symbol"));
        }

        let mut depth = 1usize;
        loop {
            self.skip_ws_and_comments();
            match self.peek() {
                None => return Err(ScriptError::Syntax("unclosed parenthesis")),
                Some(b'(') => {
                    depth += 1;
                    self.pos += 1;
                }
                Some(b')') => {
                    depth -= 1;
                    self.pos += 1;
                    if depth == 0 {
                        break;
                    }
                }
                Some(_) => self.token()?,
            }
        }
        Ok(TopCommand {
            start,
            end: self.pos,
            head: Head::parse(&text[head_start..head_end]),
            args: text[head_end..self.pos - 1].trim(),
        })
    }
}

impl<'a> Iterator for Scanner<'a> {
    type Item = Result<TopCommand<'a>, ScriptError>;

    fn next(&mut self) -> Option<Self::Item> {
        self.skip_ws_and_comments();
        if self.pos >= self.text.len() {
            return None;
        }
        let cmd = self.command();
        if cmd.is_err() {
            self.pos = self.text.len();
        }
        Some(cmd)
    }
}

fn is_delimiter(b: u8) -> bool {
    matches!(
        b,
        b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b'"' | b'|'
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_strips_single_final_check_sat() {
        let script = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";
        assert_eq!(
            CliScript::parse(script),
            Ok(CliScript {
                logic: Some("ALL"),
                body: "\n(declare-const x Int)\n(assert (> x 0))\n",
            })
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(set-logic ALL)\n(check-sat)\n"),
            Err(ScriptError::ForbiddenCommand("set-logic".into()))
        );
    }

    #[test]
    fn split_rejects_missing_multiple_and_non_final_check_sat() {
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(assert (> x 0))\n"),
            Err(ScriptError::MissingCheckSat)
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(check-sat)\n(check-sat)\n"),
            Err(ScriptError::MultipleCheckSat)
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(check-sat)\n(assert (> x 0))\n"),
            Err(ScriptError::TrailingCommands)
        );
        assert_eq!(
            split_cli_script("(declare-const b Bool)\n(check-sat b)\n"),
            Err(ScriptError::MalformedCheckSat)
        );
    }

    #[test]
    fn split_ignores_check_sat_in_comments_strings_and_quoted_symbols() {
        let only_decoy = concat!(
            "; (check-sat)\n",
            "(declare-const |(check-sat)| String)\n",
            "(assert (= |(check-sat)| \"(check-sat) \"\"(check-sat)\"\"\"))\n",
        );
        assert_eq!(
            split_cli_script(only_decoy),
            Err(ScriptError::MissingCheckSat)
        );

        let with_final = format!("{only_decoy}(check-sat)\n");
        let split = split_cli_script(&with_final).unwrap();
        assert_eq!(split.body, only_decoy);
    }

    #[test]
    fn split_rejects_output_and_control_commands() {
        for cmd in [
            "(get-model)",
            "(check-sat-assuming (true))",
            "(|get-model|)",
        ] {
            let script = format!("(declare-const x Int)\n{cmd}\n(check-sat)\n");
            assert!(
                matches!(
                    split_cli_script(&script),
                    Err(ScriptError::ForbiddenCommand(_))
                ),
                "expected {cmd} to be rejected"
            );
        }
    }
}
