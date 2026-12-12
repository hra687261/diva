//! The Rust frontend of DIVA (untrusted).
//!
//! `rust-frontend ROOT.rs` reads the crate whose root file is `ROOT.rs`, with the files of
//! its modules (`modules`), and prints its program as S-expressions (`lower`, then `emit`),
//! which `Diva/Frontend/Sexp.lean` reads. rustc must already accept the crate: the
//! frontend doesn't check the types.
//!
//! `rust-frontend --crate ROOT.rs` prints the files of the crate and its entry points
//! (`crate_info`). `rust-frontend ROOT.rs FILE.rs ...` reads these files as the files of
//! the modules, in the same order: DIVA gives copies of the files. With
//! `--conversion-check` first, a cast with `as` fails when its value doesn't fit in its type.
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

/// The error `msg` at `span` of the file `path`, whose text is `text`, as DIVA prints its
/// messages: `path:line:col-col: msg`, or `path:line:col-line:col: msg` over several lines,
/// from the first character to the last one. Columns count characters from 1. Under it,
/// as in clang: the line where `span` starts, with its number, then `^` under the code of
/// `span`, up to the end of its first line.
fn error_message(path: &str, text: &str, span: Span, msg: &str) -> String {
    let (start, end) = (span.start(), span.end());
    // `column` counts from 0, and `end` is the column after the last character
    let (c1, c2) = (start.column + 1, end.column);
    let place = if start.line == end.line {
        format!("{path}:{}:{c1}-{}", start.line, c2.max(c1))
    } else {
        format!("{path}:{}:{c1}-{}:{c2}", start.line, end.line)
    };
    let line = text.lines().nth(start.line.saturating_sub(1)).unwrap_or("");
    let stop = if start.line == end.line { end.column } else { line.chars().count() };
    // under the code before `span`: a tab under each tab, so that the `^` line up
    let pad: String =
        line.chars().take(start.column).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
    let num = start.line.to_string();
    // the width of the column of line numbers, as in clang
    let width = num.len().max(4);
    let carets = "^".repeat(stop.saturating_sub(start.column).max(1));
    format!(
        "{place}: {msg}\n{}{num} | {line}\n{}| {pad}{carets}",
        " ".repeat(width + 1 - num.len()),
        " ".repeat(width + 2)
    )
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
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let conversion_check = args.first().is_some_and(|a| a == "--conversion-check");
    if conversion_check {
        args.remove(0);
    }
    let (info, files) = match args.as_slice() {
        [flag, root] if flag == "--crate" => (true, std::slice::from_ref(root)),
        [root, ..] if !root.starts_with("--") => (false, args.as_slice()),
        _ => {
            eprintln!("usage: rust-frontend --crate ROOT.rs | rust-frontend [--conversion-check] ROOT.rs [FILE.rs ...]");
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
        lower::krate(&c).and_then(|mut f| {
            f.conversion_check = conversion_check;
            emit::program(&f)
        })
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
