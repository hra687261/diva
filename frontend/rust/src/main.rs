//! The Rust frontend of DIVA (untrusted).
//!
//! `rust-frontend FILE.rs` parses the file with `syn`, and prints its program as
//! S-expressions (`lower`, then `emit`), which `Diva/Frontend/Sexp.lean` reads. rustc must
//! already accept the file: the frontend doesn't check the types.
//!
//! Build: `frontend/rust/build.sh`.

mod contract;
mod emit;
mod ir;
mod lower;
mod sexp;
mod types;

use std::fs;
use std::process::ExitCode;

use proc_macro2::Span;

/// The error `msg` at `span` of the file `path`, whose text is `src`, as OCaml prints its
/// errors: the position, the line of the error with `^` under it, then `msg`.
fn error_message(path: &str, src: &str, span: Span, msg: &str) -> String {
    let (start, end) = (span.start(), span.end());
    let mut out = if start.line == end.line {
        format!("File \"{path}\", line {}, characters {}-{}:\n", start.line, start.column, end.column)
    } else {
        format!(
            "File \"{path}\", lines {}-{}, characters {}-{}:\n",
            start.line, end.line, start.column, end.column
        )
    };
    if start.line == end.line {
        if let Some(line) = src.lines().nth(start.line - 1) {
            let n = start.line.to_string();
            let carets = "^".repeat((end.column - start.column).max(1));
            out += &format!("{n} | {line}\n{} | {}{carets}\n", " ".repeat(n.len()), " ".repeat(start.column));
        }
    }
    out + &format!("Error: {msg}")
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [path] = args.as_slice() else {
        eprintln!("usage: rust-frontend FILE.rs");
        return ExitCode::from(2);
    };
    let src = match fs::read_to_string(path) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(2);
        }
    };
    let file = match syn::parse_file(&src) {
        Ok(file) => file,
        Err(e) => {
            eprintln!("{}", error_message(path, &src, e.span(), &e.to_string()));
            return ExitCode::from(2);
        }
    };
    match lower::file(&file).and_then(|f| emit::program(&f)) {
        Ok(program) => {
            println!("{program}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            let msg = format!("DIVA doesn't support {}", e.what);
            eprintln!("{}", error_message(path, &src, e.span, &msg));
            ExitCode::from(2)
        }
    }
}
