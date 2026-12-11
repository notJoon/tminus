//! Top-level command scanner for SMT-LIB2 text. Terms are skipped, not parsed.

use std::fmt;

use crate::ScriptError;

pub(crate) struct TopCommand<'a> {
    pub start: usize,
    pub end: usize,
    pub head: Head<'a>,
    /// Trimmed text between the head and the closing parenthesis.
    pub args: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Head<'a> {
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
pub(crate) struct Scanner<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> Scanner<'a> {
    pub(crate) fn new(text: &'a str) -> Self {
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
