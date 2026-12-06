(* An executable that uses the local library `mylib`, which uses the library `base`. DIVA
   reads the modules that the program needs: `Mylib.Calc`, `Mylib.Util` and
   `Base.Consts`, but not `Mylib.Unused`. *)
let () = print_int (Mylib.Calc.twice 3)
