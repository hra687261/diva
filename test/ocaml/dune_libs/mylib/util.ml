(* In the library, the module `Util` is `Mylib.Util`. *)
let next x = x + Base.Consts.one
(*@ r = next x requires 0 <= x && x < 100 ensures r = x + 1 *)
