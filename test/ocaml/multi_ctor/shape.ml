(* The first file of the program `multi_ctor.ml`: the module `Shape`. *)

type t = Circle of int | Square of int

let area s = match s with Circle r -> 3 * r * r | Square a -> a * a
