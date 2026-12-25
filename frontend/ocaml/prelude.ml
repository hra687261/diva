(* The functions of OCaml's standard library that [diva ocaml] knows, written in OCaml
   (untrusted).

   The frontend translates this file with the program, and adds the functions that the
   program uses before it. Each one behaves as the function of the same name in OCaml
   5.4's standard library: the same results, the same exceptions, and its arguments
   computed in the same order. Most are copied from it.

   [[@diva.unchecked]] marks an operation whose result can't overflow, so it gets no
   overflow check: a count of the elements of a list, which has fewer than [max_int]
   elements.

   [[@diva.inline]] marks a function whose code is copied at each call that gives all
   its arguments. For a function that takes a function [f] as an argument: in the copy,
   [f] is the function given by the call, which DIVA's analysis knows. Without the copy,
   the analysis knows nothing about [f]: the hint of a parameter doesn't describe a
   function. For [fst] and [snd]: in the copy, the result is a field of the argument,
   which the facts of the analysis can relate. *)

let[@diva.inline] fst (a, _) = a
let[@diva.inline] snd (_, b) = b
let abs x = if x >= 0 then x else -x
let min a b = if a <= b then a else b
let max a b = if a >= b then a else b
let succ n = n + 1
let pred n = n - 1

module List = struct
  let hd = function [] -> failwith "hd" | a :: _ -> a
  let tl = function [] -> failwith "tl" | _ :: l -> l

  let rec nth_aux l n =
    match l with
    | [] -> failwith "nth"
    | a :: l -> if n = 0 then a else nth_aux l ((n - 1) [@diva.unchecked])

  let nth l n = if n < 0 then invalid_arg "List.nth" else nth_aux l n
  let rec append l1 l2 = match l1 with [] -> l2 | a :: l -> a :: append l l2

  let rec rev_append l1 l2 =
    match l1 with [] -> l2 | a :: l -> rev_append l (a :: l2)

  let rev l = rev_append l []

  let[@diva.inline] map f l =
    let rec map = function
      | [] -> []
      | a :: l ->
          let r = f a in
          r :: map l
    in
    map l

  let[@diva.inline] iter f l =
    let rec iter = function
      | [] -> ()
      | a :: l ->
          f a;
          iter l
    in
    iter l

  let[@diva.inline] fold_left f accu l =
    let rec fold_left accu l =
      match l with [] -> accu | a :: l -> fold_left (f accu a) l
    in
    fold_left accu l

  let[@diva.inline] fold_right f l accu =
    let rec fold_right l =
      match l with [] -> accu | a :: l -> f a (fold_right l)
    in
    fold_right l

  let[@diva.inline] exists p l =
    let rec exists = function [] -> false | a :: l -> p a || exists l in
    exists l

  let[@diva.inline] for_all p l =
    let rec for_all = function [] -> true | a :: l -> p a && for_all l in
    for_all l

  let rec mem x = function [] -> false | a :: l -> a = x || mem x l

  let[@diva.inline] filter p l =
    let rec filter = function
      | [] -> []
      | x :: l -> if p x then x :: filter l else filter l
    in
    filter l

  let[@diva.inline] find p l =
    let rec find = function
      | [] -> raise Not_found
      | x :: l -> if p x then x else find l
    in
    find l

  let rec assoc x = function
    | [] -> raise Not_found
    | (a, b) :: l -> if a = x then b else assoc x l

  let rec nth_opt_aux l n =
    match l with
    | [] -> None
    | a :: l -> if n = 0 then Some a else nth_opt_aux l ((n - 1) [@diva.unchecked])

  let nth_opt l n = if n < 0 then invalid_arg "List.nth" else nth_opt_aux l n
  let rec flatten = function [] -> [] | l :: r -> append l (flatten r)
  let concat l = flatten l

  let[@diva.inline] init len f =
    let rec init i = if i >= len then [] else let r = f i in r :: init ((i + 1) [@diva.unchecked]) in
    if len < 0 then invalid_arg "List.init" else init 0

  let[@diva.inline] mapi f l =
    let rec mapi i = function
      | [] -> []
      | a :: l ->
          let r = f i a in
          r :: mapi ((i + 1) [@diva.unchecked]) l
    in
    mapi 0 l

  let[@diva.inline] iteri f l =
    let rec iteri i = function
      | [] -> ()
      | a :: l ->
          f i a;
          iteri ((i + 1) [@diva.unchecked]) l
    in
    iteri 0 l

  let[@diva.inline] rev_map f l =
    let rec rmap accu = function [] -> accu | a :: l -> rmap (f a :: accu) l in
    rmap [] l

  let[@diva.inline] filter_map f l =
    let rec aux accu = function
      | [] -> rev accu
      | x :: l -> ( match f x with None -> aux accu l | Some v -> aux (v :: accu) l)
    in
    aux [] l

  let[@diva.inline] find_opt p l =
    let rec find = function [] -> None | x :: l -> if p x then Some x else find l in
    find l

  let[@diva.inline] partition p l =
    let rec part yes no = function
      | [] -> (rev yes, rev no)
      | x :: l -> if p x then part (x :: yes) no l else part yes (x :: no) l
    in
    part [] [] l

  let rec assoc_opt x = function
    | [] -> None
    | (a, b) :: l -> if a = x then Some b else assoc_opt x l

  let rec mem_assoc x = function
    | [] -> false
    | (a, _) :: l -> a = x || mem_assoc x l
end

module Int = struct
  let neg x = -x
  let abs x = if x >= 0 then x else -x
  let succ x = x + 1
  let pred x = x - 1
  let equal (x : int) y = x = y
  let compare (x : int) y = if x < y then -1 else if x > y then 1 else 0
  let min (x : int) y = if x <= y then x else y
  let max (x : int) y = if x >= y then x else y
end

module Fun = struct
  let id x = x
  let const c _ = c
  let[@diva.inline] flip f x y = f y x
  let[@diva.inline] negate p v = not (p v)
end

module Char = struct
  let chr n = if n < 0 || n > 255 then invalid_arg "Char.chr" else Char.unsafe_chr n
end

let ( @ ) l1 l2 = List.append l1 l2

module Option = struct
  let get = function Some v -> v | None -> invalid_arg "option is None"
  let is_some = function None -> false | Some _ -> true
  let is_none = function None -> true | Some _ -> false
  let[@diva.inline] map f o = match o with None -> None | Some v -> Some (f v)
  let some v = Some v
  let join = function Some o -> o | None -> None
  let[@diva.inline] bind o f = match o with None -> None | Some v -> f v
  let[@diva.inline] iter f o = match o with None -> () | Some v -> f v
  let to_list = function None -> [] | Some v -> [ v ]
end
