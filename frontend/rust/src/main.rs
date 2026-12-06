//! The Rust frontend of DIVA (untrusted).
//!
//! `rust-frontend ROOT.rs` reads the crate whose root file is `ROOT.rs`, with the files of
//! its modules (`modules`), and prints its program as S-expressions (`lower`, then `emit`),
//! which `Diva/Frontend/Sexp.lean` reads. rustc must already accept the crate: the
//! frontend doesn't check the types.
//!
//! `rust-frontend --crate ROOT.rs` prints the files of the crate and its entry points
//! (`crate_info`). `rust-frontend ROOT.rs FILE.rs ...` reads these files as the files of
//! the modules, in the same order: DIVA gives copies of the files.
//!
//! Build: `frontend/rust/build.sh`.

mod contract;
mod emit;
mod ir;
mod lower;
mod modules;
mod sexp;
mod types;

use std::process::ExitCode;

use proc_macro2::Span;

use modules::LoadError;
use sexp::Sexp;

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

/// The S-expression `(crate (files "PATH" ...) (entries "f" ...))` of the crate `c`. The
/// entries are the functions that another crate may call: the `pub` functions whose
/// modules are `pub`.
fn crate_info(c: &modules::Crate) -> Sexp {
    let strings = |kind: &str, xs: Vec<&str>| {
        Sexp::List(std::iter::once(Sexp::atom(kind)).chain(xs.into_iter().map(Sexp::str)).collect())
    };
    let files = c.sources.iter().map(|s| s.path.as_str()).collect();
    let entries = c.functions.iter().filter(|f| f.public).map(|f| f.name.as_str()).collect();
    Sexp::List(vec![Sexp::atom("crate"), strings("files", files), strings("entries", entries)])
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (info, files) = match args.as_slice() {
        [flag, root] if flag == "--crate" => (true, std::slice::from_ref(root)),
        [root, ..] if !root.starts_with("--") => (false, args.as_slice()),
        _ => {
            eprintln!("usage: rust-frontend --crate ROOT.rs | rust-frontend ROOT.rs [FILE.rs ...]");
            return ExitCode::from(2);
        }
    };
    // the files of the modules, if they are given after the root
    let given = if files.len() > 1 { Some(&files[1..]) } else { None };
    let sources = match modules::load(&files[0], given) {
        Ok(sources) => sources,
        Err(LoadError::Io(msg)) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
        Err(LoadError::At { path, text, error }) => {
            eprintln!("{}", error_message(&path, &text, error.span, &error.msg));
            return ExitCode::from(2);
        }
    };
    let result = modules::Crate::new(&sources).and_then(|c| {
        if info {
            return Ok(crate_info(&c));
        }
        lower::krate(&c).and_then(|f| emit::program(&f))
    });
    match result {
        Ok(out) => {
            println!("{out}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            let s = &sources[e.file];
            eprintln!("{}", error_message(&s.path, &s.text, e.error.span, &e.error.msg));
            ExitCode::from(2)
        }
    }
}
