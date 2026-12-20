//! Bound CPU work and external tools even when they cannot poll a deadline.
use std::io::{self, Read, Write};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

/// Returns stdout on success, or the trimmed stderr as the error.
pub fn check(output: Output) -> io::Result<Vec<u8>> {
    if !output.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&output.stderr).trim().to_owned(),
        ));
    }
    Ok(output.stdout)
}

pub fn checked_output(cmd: &mut Command, input: &[u8], timeout: Duration) -> io::Result<Vec<u8>> {
    check(output(cmd, input, timeout)?)
}

pub fn output(cmd: &mut Command, input: &[u8], timeout: Duration) -> io::Result<Output> {
    output_with_timeout(cmd, input, timeout, |_| {})
}

pub fn output_with_timeout(
    cmd: &mut Command,
    input: &[u8],
    timeout: Duration,
    on_timeout: impl FnOnce(&[u8]),
) -> io::Result<Output> {
    if timeout.is_zero() {
        return Err(io::ErrorKind::TimedOut.into());
    }
    let start = Instant::now();
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let stderr = child.stderr.take().unwrap();
    thread::scope(|scope| {
        // Drain both pipes while writing large IR programs.
        let writer = scope.spawn(move || stdin.write_all(input));
        let out = scope.spawn(|| read_all(stdout));
        let err = scope.spawn(|| read_all(stderr));
        let status = loop {
            // Keep the process group addressable while descendants still own pipes.
            if out.is_finished()
                && err.is_finished()
                && writer.is_finished()
                && let Some(status) = child.try_wait()?
            {
                break status;
            }
            let remaining = timeout.saturating_sub(start.elapsed());
            if remaining.is_zero() {
                // go run and go test may have descendants holding the pipes open.
                #[cfg(unix)]
                let _ = Command::new("/bin/kill")
                    .args(["-KILL", &format!("-{}", child.id())])
                    .status();
                let _ = child.kill();
                child.wait()?;
                if let Ok(bytes) = out.join().unwrap() {
                    on_timeout(&bytes);
                }
                return Err(io::ErrorKind::TimedOut.into());
            }
            thread::sleep(remaining.min(Duration::from_millis(2)));
        };
        if status.success() {
            writer.join().unwrap()?;
        }
        Ok(Output {
            status,
            stdout: out.join().unwrap()?,
            stderr: err.join().unwrap()?,
        })
    })
}

fn read_all(mut pipe: impl Read) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    pipe.read_to_end(&mut bytes)?;
    Ok(bytes)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn timeout_closes_inherited_output_pipes() {
        let start = Instant::now();
        let result = output(
            Command::new("sh").args(["-c", "sleep 5 &"]),
            &[],
            Duration::from_millis(100),
        );
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::TimedOut);
        assert!(start.elapsed() < Duration::from_secs(3));
    }
}
