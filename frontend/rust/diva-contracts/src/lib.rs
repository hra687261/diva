//! The contracts of DIVA for Rust. They do nothing when the program is built: they only
//! let rustc accept the program. DIVA reads them from the source.
//!
//! ```ignore
//! use diva_contracts::{ensures, invariant, requires};
//!
//! #[requires(n >= 0)]
//! #[ensures(|r| r == n)]
//! fn count(n: i32) -> i32 {
//!     let mut i = 0;
//!     while i < n {
//!         invariant!(0 <= i && i <= n);
//!         i += 1;
//!     }
//!     i
//! }
//! ```

use proc_macro::TokenStream;

/// `#[requires(e)]`: `e` holds when the function is called. Gives back the function.
#[proc_macro_attribute]
pub fn requires(_condition: TokenStream, function: TokenStream) -> TokenStream {
    function
}

/// `#[ensures(|r| e)]`: `e` holds for the result `r` of the function. Gives back the
/// function.
#[proc_macro_attribute]
pub fn ensures(_condition: TokenStream, function: TokenStream) -> TokenStream {
    function
}

/// `invariant!(e);`: at the start of the body of a loop. `e` holds each time the loop tests
/// its condition: before the first run of the body, and after each run. Gives nothing.
#[proc_macro]
pub fn invariant(_condition: TokenStream) -> TokenStream {
    TokenStream::new()
}
