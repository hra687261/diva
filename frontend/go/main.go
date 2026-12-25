// The Go frontend of DIVA (trusted). `go-frontend FILE.go...` type-checks the files of a
// package `main` and prints them as S-expressions for `Diva/Frontend/Sexp.lean`.
// `go-frontend DIR` does the same for the package `main` of the module in `DIR` (or of its
// `go.mod`), with the packages of the module that it imports (`project.go`).
// `go-frontend --files DIR` prints their files.
//
//   - A function or a global variable `X` of the package `p/q` of the module is `p/q.X`.
//
//   - An assignment `x = v` is `let x = v in ...`, as in the C frontend.
//
//   - The code after an `if` or a loop is a function `%k` of the locals they assign.
//
//   - A loop is a recursive function `%loop` of the locals it assigns.
//
//   - An overflow is a failure, though Go wraps around. With `--wrap`, it wraps around.
//
//   - An array is copied where Go copies it: on `=`, on a call, on `return`, and for `range`
//     with a value. A struct with an array in a field is copied with it.
//
//   - A slice is a record: its array, the offset of its first element in the array, its
//     length and its capacity. `s[a:b]` shares the array of `s`. `append` writes in this
//     array if the capacity allows, else in a new array of twice the capacity.
//
//   - A global variable `x` is a ref: a read is `!x`, and `x = v` is `x := v`.
//
//   - `panic(...)` fails. `os.Exit(e)` in `main` gives `e`.
//
//   - A body that is only `panic(...)` is a stub, for `diva go synth`.
//
//   - A contract is `//@ requires e` and `//@ ensures e` before a function, and a loop
//     invariant is `//@ invariant e` before a `for` (`contract.go`).
package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"os"
	"slices"
	"sort"
	"strconv"
	"strings"
)

// unsupportedError is a construct that DIVA doesn't support, at a position of the file.
type unsupportedError struct {
	pos token.Pos
	msg string
}

func unsupported(n ast.Node, msg string) {
	panic(unsupportedError{n.Pos(), "DIVA doesn't support " + msg})
}

// The S-expressions, as text.

func atom(x any) string        { return fmt.Sprint(x) }
func str(s string) string      { return strconv.Quote(s) }
func list(xs ...string) string { return "(" + strings.Join(xs, " ") + ")" }

// translator holds what the translation of the file needs.
type translator struct {
	fset  *token.FileSet
	info  *types.Info
	funcs map[*types.Func]*ast.FuncDecl
	// the calls of each function, for the groups of recursive functions
	calls map[*ast.FuncDecl][]*ast.FuncDecl
	// the package `main`, and the other packages, by their path in the module
	pkg  *types.Package
	pkgs map[*types.Package]string
	// the byte of the program where each file starts: the files are one text
	base map[*token.File]int
	// the comments with a line `//@`, by the line of their last comment, and those used
	annots    map[line]*ast.CommentGroup
	annotUsed map[*ast.CommentGroup]bool
	// the global variables: refs, by object, with their name
	globals map[types.Object]string
}

// function holds what the translation of one function needs.
type function struct {
	*translator
	decl *ast.FuncDecl
	// the name in DIVA of each local
	names map[types.Object]string
	used  map[string]int
	// the code of `break` and `continue` in the loops and `switch`es around the code
	loops []loopJumps
	main  bool
	// the named result of the function, if it has one
	result types.Object
	// the join functions `%k` of the function, its loops `("%loop" TYPE ...)`, their
	// invariants `("%loop" TERM ...)`, and the bytes of the loops without invariants
	joins, loopTys, loopInvs, bareLoops []string
}

// loopJumps is the code of `break` and `continue` in a loop or a `switch`. `label` is the
// label of the loop, if it has one. `loop` is false for a `switch`, which `continue`
// doesn't leave.
type loopJumps struct {
	brk, cont string
	label     types.Object
	loop      bool
}

// offset is the byte of the program at the position `p`.
func (t *translator) offset(p token.Pos) int {
	file := t.fset.File(p)
	return t.base[file] + file.Offset(p)
}

// at is the bytes of the node `n`: `START STOP`.
func (t *translator) at(n ast.Node) string {
	return atom(t.offset(n.Pos())) + " " + atom(t.offset(n.End()))
}

// name is the name in DIVA of the function or global variable `obj`: `X`, or `p/q.X` in
// the package `p/q` of the module.
func (t *translator) name(obj types.Object) string {
	if obj.Pkg() == nil || obj.Pkg() == t.pkg {
		return obj.Name()
	}
	return t.pkgs[obj.Pkg()] + "." + obj.Name()
}

// pkgMember is the name `X` of `p.X`, if `e` is a member of an imported package `p`.
func (t *translator) pkgMember(e ast.Expr) (*ast.Ident, bool) {
	sel, ok := e.(*ast.SelectorExpr)
	if !ok {
		return nil, false
	}
	id, ok := sel.X.(*ast.Ident)
	if !ok {
		return nil, false
	}
	_, isPkg := t.info.Uses[id].(*types.PkgName)
	return sel.Sel, isPkg
}

// node is `(KIND START STOP args...)`.
func (t *translator) node(kind string, n ast.Node, args ...string) string {
	return list(append([]string{kind, t.at(n)}, args...)...)
}

func (t *translator) unit(n ast.Node) string { return t.node("unit", n) }
func (t *translator) varRef(n ast.Node, x string) string {
	return t.node("var", n, str(x))
}
func (t *translator) letin(n ast.Node, x, a, b string) string {
	return t.node("letin", n, str(x), a, b)
}
func (t *translator) app(n ast.Node, f, a string) string { return t.node("app", n, f, a) }
func (t *translator) lam(n ast.Node, x, b string) string { return t.node("lam", n, str(x), b) }
func (t *translator) ite(n ast.Node, c, a, b string) string {
	return t.node("ite", n, c, a, b)
}
func (t *translator) binop(n ast.Node, op, a, b string) string {
	return t.node("binop", n, op, a, b)
}
func (t *translator) fail(n ast.Node) string {
	return t.node("assert", n, t.node("bool", n, "false"))
}

// intType is the width and the sign of the integer type `ty`, if it is one.
func intType(ty types.Type) (bits int, signed bool, ok bool) {
	b, isBasic := ty.Underlying().(*types.Basic)
	if !isBasic {
		return 0, false, false
	}
	switch b.Kind() {
	case types.Int, types.Int64:
		return 64, true, true
	case types.Int8:
		return 8, true, true
	case types.Int16:
		return 16, true, true
	case types.Int32:
		return 32, true, true
	case types.Uint, types.Uint64:
		return 64, false, true
	case types.Uint8:
		return 8, false, true
	case types.Uint16:
		return 16, false, true
	case types.Uint32:
		return 32, false, true
	}
	return 0, false, false
}

func isBool(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// structType is the struct that `ty` is, if it is one.
func structType(ty types.Type) (*types.Struct, bool) {
	s, ok := ty.Underlying().(*types.Struct)
	return s, ok
}

// seqType is the type of the elements of `ty`, if `ty` is an array or a slice, and
// whether it is an array.
func seqType(ty types.Type) (elem types.Type, isArray bool, ok bool) {
	switch t := ty.Underlying().(type) {
	case *types.Array:
		return t.Elem(), true, true
	case *types.Slice:
		return t.Elem(), false, true
	}
	return nil, false, false
}

// hasArray is true if a value of type `ty` holds an array: it is one, or a struct with an
// array in a field. Go copies this array where the value is assigned, passed or returned.
func hasArray(ty types.Type) bool {
	switch t := ty.Underlying().(type) {
	case *types.Array:
		return true
	case *types.Struct:
		for i := range t.NumFields() {
			if hasArray(t.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// fieldTypes is `(record T ...)`, with the type `each(t)` of each field of the struct `s`.
func fieldTypes(s *types.Struct, each func(types.Type) string) string {
	tys := []string{"record"}
	for i := range s.NumFields() {
		tys = append(tys, each(s.Field(i).Type()))
	}
	return list(tys...)
}

// machineType is the type `ty`, for type hints and `prove`.
func machineType(n ast.Node, ty types.Type) string {
	if ty == nil {
		return "unit"
	}
	// an array has the length of its type. A slice is the record of its array, of any
	// length, and its offset, length and capacity (`sliceArray`, ...).
	if a, ok := ty.Underlying().(*types.Array); ok {
		return list("array", machineType(n, a.Elem()), atom(a.Len()))
	}
	if elem, _, ok := seqType(ty); ok {
		i := machineType(n, types.Typ[types.Int])
		return list("record", list("array", machineType(n, elem)), i, i, i)
	}
	if isBool(ty) {
		return "bool"
	}
	if s, ok := structType(ty); ok {
		return fieldTypes(s, func(t types.Type) string { return machineType(n, t) })
	}
	bits, signed, ok := intType(ty)
	if !ok {
		unsupported(n, "this type (only integers, `bool`, structs, arrays and slices, for now)")
	}
	if signed {
		return list("machine", atom(bits))
	}
	return list("machine", atom(bits), "unsigned")
}

// wrap is `--wrap`: an integer that overflows wraps around, as in Go, instead of failing.
var wrap bool

// overflow is `e`, followed by the check that its value fits in `ty`. With `--wrap`, it is
// `e` modulo `2^bits`, from the smallest value of `ty`: `((e - lo) mod m + m) mod m + lo`.
// DIVA's `mod` has the sign of `e - lo`, so `m` is added before the second `mod`.
func (t *translator) overflow(n ast.Node, ty types.Type, e string) string {
	bits, signed, ok := intType(ty)
	if !ok {
		unsupported(n, "this operation (only on integers, for now)")
	}
	if wrap {
		m := new(big.Int).Lsh(big.NewInt(1), uint(bits))
		lo := big.NewInt(0)
		if signed {
			lo.Neg(new(big.Int).Rsh(m, 1))
		}
		num := func(v *big.Int) string { return t.node("int", n, v.String()) }
		r := t.binop(n, "mod", t.binop(n, "sub", e, num(lo)), num(m))
		return t.binop(n, "add", t.binop(n, "mod", t.binop(n, "add", r, num(m)), num(m)), num(lo))
	}
	if signed {
		return t.node("overflow", n, atom(bits), e)
	}
	return t.node("overflow", n, atom(bits), "unsigned", e)
}

// fresh is a new name, from `x`: `x`, then `x%2`, ...
func (f *function) fresh(x string) string {
	f.used[x]++
	if f.used[x] == 1 {
		return x
	}
	return fmt.Sprintf("%s%%%d", x, f.used[x])
}

// local is the name of the local `id`.
func (f *function) local(id *ast.Ident) string {
	obj := f.info.ObjectOf(id)
	x, ok := f.names[obj]
	if !ok {
		unsupported(id, "this name")
	}
	return x
}

// define gives a name to the local that `id` defines.
func (f *function) define(id *ast.Ident) string {
	obj := f.info.Defs[id]
	if obj == nil {
		unsupported(id, "this name")
	}
	x := f.fresh(id.Name)
	f.names[obj] = x
	return x
}

var arith = map[token.Token]string{
	token.ADD: "add", token.SUB: "sub", token.MUL: "mul", token.QUO: "div", token.REM: "mod",
	token.AND: "band", token.OR: "bor", token.XOR: "bxor", token.AND_NOT: "band",
	token.SHL: "shl", token.SHR: "shr",
}

// fits are the operators whose result fits in the type: `%` gives `0` for `MinInt % -1`,
// and `>>` by at least the width gives `0` or `-1`.
var fits = map[token.Token]bool{
	token.REM: true, token.AND: true, token.OR: true, token.XOR: true, token.AND_NOT: true,
	token.SHR: true,
}

// complement is `^a` on the integer type `ty`: `-1 - a`, or `max - a` if `ty` is unsigned.
func (f *function) complement(n ast.Node, ty types.Type, a string) string {
	bits, signed, ok := intType(ty)
	if !ok {
		unsupported(n, "this operation (only on integers, for now)")
	}
	all := "-1"
	if !signed {
		all = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits)), big.NewInt(1)).String()
	}
	return f.binop(n, "sub", f.node("int", n, all), a)
}

// arithOp is `a op b` on the integer type `ty`, checked for overflow unless it `fits`. A
// negative shift amount panics in Go, and fails in the core.
func (f *function) arithOp(n ast.Node, op token.Token, ty types.Type, a, b string) string {
	// `a &^ b` is `a & ^b`
	if op == token.AND_NOT {
		b = f.complement(n, ty, b)
	}
	v := f.binop(n, arith[op], a, b)
	if fits[op] {
		return v
	}
	return f.overflow(n, ty, v)
}
var cmp = map[token.Token]string{token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge"}

// expr is the code of the expression `e`.
func (f *function) expr(e ast.Expr) string {
	tv := f.info.Types[e]
	// a constant, such as `3`, `1 << 4` or the name of a `const`
	if tv.Value != nil {
		switch tv.Value.Kind() {
		case constant.Int:
			return f.node("int", e, tv.Value.ExactString())
		case constant.Bool:
			return f.node("bool", e, atom(constant.BoolVal(tv.Value)))
		}
		unsupported(e, "this constant (only integers and booleans, for now)")
	}
	// a global variable of another package: its constants are above
	if m, ok := f.pkgMember(e); ok {
		return f.read(m)
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return f.expr(e.X)
	case *ast.Ident, *ast.IndexExpr, *ast.SelectorExpr:
		if p, ok := f.place(e); ok {
			return f.copyOf(e, tv.Type, p)
		}
	case *ast.SliceExpr:
		return f.sliceExpr(e)
	case *ast.UnaryExpr:
		a := f.expr(e.X)
		switch e.Op {
		case token.ADD:
			return a
		case token.SUB:
			return f.overflow(e, tv.Type, f.binop(e, "sub", f.node("int", e, "0"), a))
		case token.NOT:
			return f.ite(e, a, f.node("bool", e, "false"), f.node("bool", e, "true"))
		case token.XOR:
			return f.complement(e, tv.Type, a)
		}
		unsupported(e, "this operator (for now)")
	case *ast.BinaryExpr:
		a, b := f.expr(e.X), f.expr(e.Y)
		switch e.Op {
		case token.LAND:
			return f.ite(e, a, b, f.node("bool", e, "false"))
		case token.LOR:
			return f.ite(e, a, f.node("bool", e, "true"), b)
		}
		if op, ok := cmp[e.Op]; ok {
			if _, isBasic := f.info.Types[e.X].Type.Underlying().(*types.Basic); !isBasic {
				unsupported(e, "comparisons of arrays and structs (for now)")
			}
			return f.binop(e, op, a, b)
		}
		if _, ok := arith[e.Op]; ok {
			return f.arithOp(e, e.Op, tv.Type, a, b)
		}
		unsupported(e, "this operator (for now)")
	case *ast.CallExpr:
		// `len(s)` and `cap(s)` of a slice. Those of an array are constants.
		if f.isBuiltin(e, "len") || f.isBuiltin(e, "cap") {
			if _, isArray, ok := seqType(f.info.Types[e.Args[0]].Type); ok && !isArray {
				i := sliceLen
				if f.isBuiltin(e, "cap") {
					i = sliceCap
				}
				return f.node("field", e, atom(i), f.seq(e.Args[0]))
			}
			unsupported(e, "this call (only on an array or a slice, for now)")
		}
		if f.isBuiltin(e, "make") {
			return f.makeSlice(e, tv.Type)
		}
		if f.isBuiltin(e, "append") {
			return f.appendSlice(e)
		}
		return f.call(e)
	case *ast.CompositeLit:
		if s, ok := structType(tv.Type); ok {
			return f.structLit(e, s)
		}
		if elem, isArray, ok := seqType(tv.Type); ok {
			return f.seqLit(e, tv.Type, elem, isArray)
		}
	}
	unsupported(e, "this expression (for now)")
	return ""
}

// callee is the function of the file that `c` calls, if it calls one.
func (f *function) callee(c *ast.CallExpr) *ast.FuncDecl {
	id, ok := c.Fun.(*ast.Ident)
	if m, isMember := f.pkgMember(c.Fun); isMember {
		id, ok = m, true
	}
	if !ok {
		return nil
	}
	fn, ok := f.info.Uses[id].(*types.Func)
	if !ok {
		return nil
	}
	return f.funcs[fn]
}

// call is the code of the call `c` of a function of the file, or of a conversion.
func (f *function) call(c *ast.CallExpr) string {
	// a conversion `T(e)`: only when every value of `e` fits in `T`
	if tv := f.info.Types[c.Fun]; tv.IsType() {
		if len(c.Args) != 1 {
			unsupported(c, "this conversion")
		}
		to := f.info.Types[c].Type
		from := f.info.Types[c.Args[0]].Type
		tb, ts, ok1 := intType(to)
		fb, fs, ok2 := intType(from)
		fits := ok1 && ok2 && ((ts == fs && tb >= fb) || (ts && !fs && tb > fb))
		if !fits {
			unsupported(c, "this conversion (only to a type where every value fits, for now)")
		}
		return f.expr(c.Args[0])
	}
	d := f.callee(c)
	if d == nil {
		unsupported(c.Fun, "this function (only the functions of the program, for now)")
	}
	if d.Name.Name == "main" && f.info.Defs[d.Name].Pkg() == f.pkg {
		unsupported(c, "a call of `main`")
	}
	code := f.varRef(c.Fun, f.name(f.info.Defs[d.Name]))
	if len(c.Args) == 0 {
		return f.app(c, code, f.unit(c))
	}
	for _, a := range c.Args {
		code = f.app(c, code, f.expr(a))
	}
	return code
}

// isBuiltin is `c` a call of the builtin function `name`, such as `panic`?
func (f *function) isBuiltin(c *ast.CallExpr, name string) bool {
	id, ok := c.Fun.(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := f.info.Uses[id].(*types.Builtin)
	return ok && b.Name() == name
}

// isExit is `c` a call of `os.Exit`?
func (f *function) isExit(c *ast.CallExpr) bool {
	sel, ok := c.Fun.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := f.info.Uses[sel.Sel].(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg().Path() == "os" && fn.Name() == "Exit"
}

// assigned is the locals that the nodes `ns` assign, and that are defined before `start`,
// in the order of their definitions.
func (f *function) assigned(start token.Pos, ns ...ast.Node) []types.Object {
	seen := map[types.Object]bool{}
	var objs []types.Object
	add := func(e ast.Expr) {
		id, ok := f.root(e)
		if !ok {
			return
		}
		obj := f.info.ObjectOf(id)
		if _, local := f.names[obj]; obj == nil || !local || seen[obj] || obj.Pos() >= start {
			return
		}
		seen[obj] = true
		objs = append(objs, obj)
	}
	for _, n := range ns {
		if n == nil {
			continue
		}
		ast.Inspect(n, func(n ast.Node) bool {
			switch s := n.(type) {
			case *ast.AssignStmt:
				for _, l := range s.Lhs {
					add(l)
				}
			case *ast.IncDecStmt:
				add(s.X)
			}
			return true
		})
	}
	sort.Slice(objs, func(a, b int) bool { return objs[a].Pos() < objs[b].Pos() })
	return objs
}

// params is the names of the locals `vars`, or `_` if there are none: the parameters of
// a function that gets them.
func (f *function) params(vars []types.Object) []string {
	if len(vars) == 0 {
		return []string{"_"}
	}
	xs := make([]string, len(vars))
	for i, v := range vars {
		xs[i] = f.names[v]
	}
	return xs
}

// lams is `fun x1 -> ... fun xn -> body`.
func (f *function) lams(n ast.Node, xs []string, body string) string {
	for i := len(xs) - 1; i >= 0; i-- {
		body = f.lam(n, xs[i], body)
	}
	return body
}

// callWith is the call of the function `name` on the locals `vars`, or on `()` if there
// are none.
func (f *function) callWith(n ast.Node, name string, vars []types.Object) string {
	code := f.varRef(n, name)
	if len(vars) == 0 {
		return f.app(n, code, f.unit(n))
	}
	for _, v := range vars {
		code = f.app(n, code, f.varRef(n, f.names[v]))
	}
	return code
}

// join is the code `let %k = fun x1 -> ... fun xn -> next in code(jump)`. `x1`, ...,
// `xn` are the locals `vars`, and `jump` is the call `%k x1 ... xn`. So the code of
// `next` isn't copied when several branches end with it.
func (f *function) join(n ast.Node, vars []types.Object, next func() string, code func(jump string) string) string {
	name := f.fresh("%k")
	f.joins = append(f.joins, str(name))
	k := f.lams(n, f.params(vars), next())
	return f.letin(n, name, k, code(f.callWith(n, name, vars)))
}

// stmts is the code of the statements `ss`, then of `k`. `k` is the continuation: the
// code to run after them.
func (f *function) stmts(ss []ast.Stmt, k string) string {
	if len(ss) == 0 {
		return k
	}
	s, rest := ss[0], ss[1:]
	// the code of `rest`, then of `k`
	next := func() string { return f.stmts(rest, k) }
	switch s := s.(type) {
	case *ast.BlockStmt:
		return f.stmts(append(append([]ast.Stmt{}, s.List...), rest...), k)
	case *ast.EmptyStmt:
		return next()
	case *ast.DeclStmt:
		g, ok := s.Decl.(*ast.GenDecl)
		if !ok || g.Tok != token.VAR {
			if ok && g.Tok == token.CONST {
				// the constants are replaced by their values (`expr`)
				return next()
			}
			if ok && g.Tok == token.TYPE {
				// the types are read from `go/types`
				return next()
			}
			unsupported(s, "this declaration (for now)")
		}
		var defs []func(func() string) string
		for _, spec := range g.Specs {
			v := spec.(*ast.ValueSpec)
			if len(v.Values) != 0 && len(v.Values) != len(v.Names) {
				unsupported(v, "this declaration (for now)")
			}
			for i, id := range v.Names {
				var init string
				if len(v.Values) > 0 {
					init = f.expr(v.Values[i])
				} else {
					init = f.zero(id, f.info.Defs[id].Type())
				}
				id := id
				defs = append(defs, func(body func() string) string {
					x := f.define(id)
					return f.letin(id, x, init, body())
				})
			}
		}
		return f.nest(defs, next)
	case *ast.AssignStmt:
		return f.assign(s, next)
	case *ast.IncDecStmt:
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		newValue := func(old string) string {
			return f.overflow(s, f.info.Types[s.X].Type, f.binop(s, arith[op], old, f.node("int", s, "1")))
		}
		// `a[i]++` computes `i` once
		if ix, ok := f.index(s.X); ok {
			return f.setIndex(s, ix, newValue, next())
		}
		return f.store(s, s.X, newValue(f.expr(s.X)), next())
	case *ast.ExprStmt:
		c, ok := s.X.(*ast.CallExpr)
		if !ok {
			unsupported(s, "this statement (for now)")
		}
		if f.isBuiltin(c, "panic") {
			return f.letin(s, "_", f.fail(c), next())
		}
		if f.isExit(c) {
			if !f.main {
				unsupported(c, "`os.Exit` outside `main` (for now)")
			}
			// the program ends: the code after the call never runs
			return f.expr(c.Args[0])
		}
		return f.letin(s, "_", f.expr(c), next())
	case *ast.ReturnStmt:
		switch len(s.Results) {
		case 0:
			// `return` gives the named result, if there is one
			if f.result != nil {
				return f.varRef(s, f.names[f.result])
			}
			return f.unit(s)
		case 1:
			return f.expr(s.Results[0])
		}
		unsupported(s, "several results (for now)")
	case *ast.IfStmt:
		if s.Init != nil {
			// `if x := e; c { ... }` is `x := e`, then the `if`
			c := *s
			c.Init = nil
			return f.stmts(append([]ast.Stmt{s.Init, &c}, rest...), k)
		}
		bs := []branch{{s, f.expr(s.Cond), s.Body.List}, {s, "", nil}}
		if s.Else != nil {
			bs[1].body = []ast.Stmt{s.Else}
		}
		return f.branches(s, s.Body.Pos(), bs, false, next)
	case *ast.SwitchStmt:
		if s.Init != nil {
			c := *s
			c.Init = nil
			return f.stmts(append([]ast.Stmt{s.Init, &c}, rest...), k)
		}
		return f.switchStmt(s, next)
	case *ast.ForStmt:
		return f.forLoop(s, nil, next)
	case *ast.RangeStmt:
		return f.rangeLoop(s, nil, next)
	case *ast.LabeledStmt:
		switch loop := s.Stmt.(type) {
		case *ast.ForStmt:
			return f.forLoop(loop, f.info.Defs[s.Label], next)
		case *ast.RangeStmt:
			return f.rangeLoop(loop, f.info.Defs[s.Label], next)
		}
		unsupported(s, "a label on this statement (only on `for`, for now)")
	case *ast.BranchStmt:
		l := f.target(s)
		if s.Tok == token.BREAK {
			return l.brk
		}
		return l.cont
	}
	unsupported(s, "this statement (for now)")
	return ""
}

// target is the loop or the `switch` that the jump `s` leaves: `break` leaves the
// innermost one, `continue` the innermost loop, and a jump with a label the loop with
// this label.
func (f *function) target(s *ast.BranchStmt) loopJumps {
	if s.Tok != token.BREAK && s.Tok != token.CONTINUE {
		unsupported(s, "this jump (for now)")
	}
	for i := len(f.loops) - 1; i >= 0; i-- {
		l := f.loops[i]
		if s.Label != nil {
			if l.label != nil && l.label == f.info.Uses[s.Label] {
				return l
			}
		} else if s.Tok == token.BREAK || l.loop {
			return l
		}
	}
	unsupported(s, "this jump (for now)")
	return loopJumps{}
}

// branch is a branch of an `if` or a `switch`: its condition, and its statements. The
// last branch, `else` or `default`, has no condition: `""`.
type branch struct {
	node ast.Node
	cond string
	body []ast.Stmt
}

// branches is the code of `if c1 then b1 else if c2 then b2 ... else bn`, then of `next`.
// `start` is where the body of the `if` or the `switch` starts: the locals defined before
// it are the ones that a join may get. `isSwitch` is true for a `switch`, where `break`
// leaves the `switch`.
func (f *function) branches(all ast.Node, start token.Pos, bs []branch, isSwitch bool, next func() string) string {
	// a `break` out of the `switch` runs `next`, even in a branch that ends
	breaks := isSwitch && breaksOut(bs)
	// the branches that may run `next`
	var open []int
	for i, b := range bs {
		if breaks || !f.ends(&ast.BlockStmt{List: b.body}) {
			open = append(open, i)
		}
	}
	chain := func(bodies []string) string {
		code := bodies[len(bs)-1]
		for i := len(bs) - 2; i >= 0; i-- {
			code = f.ite(bs[i].node, bs[i].cond, bodies[i], code)
		}
		return code
	}
	if len(open) <= 1 {
		// The branches that end never run `next`. So `next` goes in the other branch,
		// without a join, and the analysis knows the conditions there. `unit` is the
		// continuation of a branch that ends: it is never used.
		bodies := make([]string, len(bs))
		for i, b := range bs {
			k := f.unit(all)
			if len(open) == 1 && open[0] == i {
				k = next()
			}
			bodies[i] = f.stmts(b.body, k)
		}
		return chain(bodies)
	}
	var nodes []ast.Node
	for _, b := range bs {
		for _, s := range b.body {
			nodes = append(nodes, s)
		}
	}
	vars := f.assigned(start, nodes...)
	return f.join(all, vars, next, func(k string) string {
		if breaks {
			f.loops = append(f.loops, loopJumps{brk: k, cont: f.innerCont()})
			defer func() { f.loops = f.loops[:len(f.loops)-1] }()
		}
		bodies := make([]string, len(bs))
		for i, b := range bs {
			bodies[i] = f.stmts(b.body, k)
		}
		return chain(bodies)
	})
}

// innerCont is the code of `continue` in the innermost loop, or `""` outside loops.
func (f *function) innerCont() string {
	for i := len(f.loops) - 1; i >= 0; i-- {
		if f.loops[i].loop {
			return f.loops[i].cont
		}
	}
	return ""
}

// breaksOut is true if a branch of `bs` has a `break` without a label that leaves the
// `switch` of the branches: one that isn't in a loop or a `switch` inside them.
func breaksOut(bs []branch) bool {
	found := false
	for _, b := range bs {
		for _, s := range b.body {
			ast.Inspect(s, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.FuncLit:
					return false
				case *ast.BranchStmt:
					if n.Tok == token.BREAK && n.Label == nil {
						found = true
					}
				}
				return true
			})
		}
	}
	return found
}

// switchStmt is the code of the `switch` `s`, then of `next`: a chain of `if`s. The value
// of `switch e` is computed once, in `%t`. `default` goes last.
func (f *function) switchStmt(s *ast.SwitchStmt, next func() string) string {
	tag := ""
	if s.Tag != nil {
		tag = f.fresh("%t")
	}
	// A case that ends with `fallthrough` goes on with the statements of the next case, in
	// the order of the file: they are copied after its own.
	n := len(s.Body.List)
	bodies := make([][]ast.Stmt, n)
	for i := n - 1; i >= 0; i-- {
		body := s.Body.List[i].(*ast.CaseClause).Body
		if k := len(body); k > 0 && isFallthrough(body[k-1]) {
			body = append(append([]ast.Stmt{}, body[:k-1]...), bodies[i+1]...)
		}
		bodies[i] = body
	}
	var bs []branch
	def := branch{s, "", nil}
	for i, c := range s.Body.List {
		c := c.(*ast.CaseClause)
		if c.List == nil {
			def = branch{c, "", bodies[i]}
			continue
		}
		// `case a, b` is `a || b`, or `%t == a || %t == b`
		cond := ""
		for i := len(c.List) - 1; i >= 0; i-- {
			e := c.List[i]
			test := f.expr(e)
			if tag != "" {
				test = f.binop(e, "eq", f.varRef(s.Tag, tag), test)
			}
			if cond == "" {
				cond = test
			} else {
				cond = f.ite(c, test, f.node("bool", c, "true"), cond)
			}
		}
		bs = append(bs, branch{c, cond, bodies[i]})
	}
	bs = append(bs, def)
	code := f.branches(s, s.Body.Pos(), bs, true, next)
	if tag != "" {
		return f.letin(s.Tag, tag, f.expr(s.Tag), code)
	}
	return code
}

// nest is the code of the definitions `defs`, one inside the other, then of `body`.
// `body` is translated after the definitions, so that it sees their names.
func (f *function) nest(defs []func(func() string) string, body func() string) string {
	if len(defs) == 0 {
		return body()
	}
	// each definition names its local before the next ones are translated
	var build func(i int) string
	build = func(i int) string {
		if i == len(defs) {
			return body()
		}
		return defs[i](func() string { return build(i + 1) })
	}
	return build(0)
}

// zero is the value of a `var` without a value: `0`, `false`, or a struct of zeros.
func (f *function) zero(n ast.Node, ty types.Type) string {
	if isBool(ty) {
		return f.node("bool", n, "false")
	}
	if _, _, ok := intType(ty); ok {
		return f.node("int", n, "0")
	}
	if s, ok := structType(ty); ok {
		fields := make([]string, s.NumFields())
		for i := range fields {
			fields[i] = f.zero(n, s.Field(i).Type())
		}
		return f.record(n, fields)
	}
	// an array of `n` zeros. A slice without a value (`nil`) has no elements.
	if elem, isArray, ok := seqType(ty); ok {
		if !isArray {
			zero := f.node("int", n, "0")
			return f.record(n, []string{f.alloc(n, zero, elem), zero, zero, zero})
		}
		return f.alloc(n, f.node("int", n, atom(ty.Underlying().(*types.Array).Len())), elem)
	}
	unsupported(n, "this type (only integers, `bool`, structs, arrays and slices, for now)")
	return ""
}

// alloc is a new array of `length` elements, each the zero of `elem`. If `elem` holds an
// array, each element gets its own zero, so that the elements don't share this array.
func (f *function) alloc(n ast.Node, length string, elem types.Type) string {
	if !hasArray(elem) {
		return f.node("alloc", n, length, f.zero(n, elem))
	}
	a := f.fresh("%a")
	av := f.varRef(n, a)
	fill := f.times(n, f.node("len", n, av), func(j string) string {
		return f.node("set", n, av, j, f.zero(n, elem))
	}, av)
	// the array starts with one zero for all its elements, then `fill` gives each its own
	return f.letin(n, a, f.node("alloc", n, length, f.zero(n, elem)), fill)
}

// times is the code of `body(%j)` for each `%j` from `0` to `length - 1`, then of `after`.
// `length` goes to a local `%l`, so that the analysis narrows `%j` by `%j < %l`.
func (f *function) times(n ast.Node, length string, body func(j string) string, after string) string {
	j, l, loop := f.fresh("%j"), f.fresh("%l"), f.fresh("%each")
	jv := f.varRef(n, j)
	next := f.app(n, f.varRef(n, loop), f.binop(n, "add", jv, f.node("int", n, "1")))
	step := f.ite(n, f.binop(n, "lt", jv, f.varRef(n, l)), f.letin(n, "_", body(jv), next), f.unit(n))
	start := f.letin(n, "_", f.app(n, f.varRef(n, loop), f.node("int", n, "0")), after)
	return f.letin(n, l, length, f.node("letrec", n, str(loop), str(j), step, start))
}

// copyOf is the value `v` of type `ty`, copied as Go copies it on `=`, on a call or on
// `return`: each array in it is a new array, with copies of the elements.
func (f *function) copyOf(n ast.Node, ty types.Type, v string) string {
	if !hasArray(ty) {
		return v
	}
	c := f.fresh("%c")
	cv := f.varRef(n, c)
	if s, ok := structType(ty); ok {
		fields := make([]string, s.NumFields())
		for i := range fields {
			fields[i] = f.copyOf(n, s.Field(i).Type(), f.node("field", n, atom(i), cv))
		}
		return f.letin(n, c, v, f.record(n, fields))
	}
	arr := ty.Underlying().(*types.Array)
	b := f.fresh("%b")
	bv := f.varRef(n, b)
	length := f.node("int", n, atom(arr.Len()))
	fill := f.times(n, length, func(j string) string {
		return f.node("set", n, bv, j, f.copyOf(n, arr.Elem(), f.node("get", n, cv, j)))
	}, bv)
	// the array starts with zeros, then `fill` sets its elements
	return f.letin(n, c, v, f.letin(n, b, f.alloc(n, length, arr.Elem()), fill))
}

// The fields of a slice.
const (
	sliceArray = iota
	sliceOffset
	sliceLen
	sliceCap
)

// typeFacts is what the type `ty` of the term `x` says: a slice is in its array, with
// `0 <= offset`, `0 <= length <= capacity`, and the same for the fields of a struct.
func typeFacts(x string, ty types.Type) []string {
	if s, ok := structType(ty); ok {
		var facts []string
		for i := range s.NumFields() {
			facts = append(facts, typeFacts(list("field", atom(i), x), s.Field(i).Type())...)
		}
		return facts
	}
	if _, isArray, ok := seqType(ty); !ok || isArray {
		return nil
	}
	field := func(i int) string { return list("field", atom(i), x) }
	le := func(a, b string) string { return list("binop", "le", a, b) }
	zero := list("int", "0")
	end := list("binop", "add", field(sliceOffset), field(sliceCap))
	return []string{le(zero, field(sliceOffset)), le(zero, field(sliceLen)),
		le(field(sliceLen), field(sliceCap)), le(end, list("alen", field(sliceArray)))}
}

// sliceField is the field `i` of the slice `s`: `sliceArray`, ...
func (t *translator) sliceField(n ast.Node, s string, i int) string {
	return t.node("field", n, atom(i), s)
}

// and is `a && b`.
func (t *translator) and(n ast.Node, a, b string) string {
	return t.ite(n, a, b, t.node("bool", n, "false"))
}

// check is `assert c`, then `body`. Go panics if `c` is false.
func (t *translator) check(n ast.Node, c, body string) string {
	return t.letin(n, "_", t.node("assert", n, c), body)
}

// element is `body(a, j)` for the element `x[i]` of the slice `x`: `a` is the array of `x`,
// and `j` the index of the element in `a`. `x` and `i` are computed once. Go panics unless
// `0 <= i < len(x)`. The length goes to a local `%l`, so that the analysis narrows `i` by
// the check.
func (f *function) element(n ast.Node, ix *ast.IndexExpr, body func(a, j string) string) string {
	s, i, l := f.fresh("%s"), f.fresh("%i"), f.fresh("%l")
	sv, iv, lv := f.varRef(ix.X, s), f.varRef(ix.Index, i), f.varRef(ix, l)
	inside := f.and(ix, f.binop(ix, "le", f.node("int", ix, "0"), iv), f.binop(ix, "lt", iv, lv))
	code := body(f.sliceField(ix, sv, sliceArray), f.binop(ix, "add", f.sliceField(ix, sv, sliceOffset), iv))
	code = f.letin(n, l, f.sliceField(ix, sv, sliceLen), f.check(ix, inside, code))
	return f.letin(n, s, f.seq(ix.X), f.letin(n, i, f.expr(ix.Index), code))
}

// sliceExpr is `x[lo:hi:max]`, of the slice or the array `x`: a slice that shares the array
// of `x`. A bound left out is `0`, `len(x)` or `cap(x)`. Go panics unless
// `0 <= lo <= hi <= max <= cap(x)`.
func (f *function) sliceExpr(e *ast.SliceExpr) string {
	ty := f.info.Types[e.X].Type
	_, isArray, ok := seqType(ty)
	if !ok {
		unsupported(e, "this slice expression (only of an array or a slice, for now)")
	}
	x := f.fresh("%s")
	xv := f.varRef(e.X, x)
	var arr, off, length, capacity string
	if isArray {
		arr, off = xv, f.node("int", e, "0")
		length = f.node("int", e, atom(ty.Underlying().(*types.Array).Len()))
		capacity = length
	} else {
		arr, off = f.sliceField(e, xv, sliceArray), f.sliceField(e, xv, sliceOffset)
		length, capacity = f.sliceField(e, xv, sliceLen), f.sliceField(e, xv, sliceCap)
	}
	// the bounds of the text go to new names, in the order of the text
	var names, values []string
	bound := func(b ast.Expr, missing string) string {
		if b == nil {
			return missing
		}
		y := f.fresh("%b")
		names = append(names, y)
		values = append(values, f.expr(b))
		return f.varRef(b, y)
	}
	lo := bound(e.Low, f.node("int", e, "0"))
	hi := bound(e.High, length)
	limit := bound(e.Max, capacity)
	le := func(a, b string) string { return f.binop(e, "le", a, b) }
	// the checks that don't always hold
	var conds []string
	if e.Low != nil {
		conds = append(conds, le(f.node("int", e, "0"), lo))
	}
	if e.Low != nil || e.High != nil {
		conds = append(conds, le(lo, hi))
	}
	if e.High != nil || e.Max != nil {
		conds = append(conds, le(hi, limit))
	}
	if e.Max != nil {
		conds = append(conds, le(limit, capacity))
	}
	sub := func(a string) string { return f.binop(e, "sub", a, lo) }
	code := f.record(e, []string{arr, off, hi, limit})
	if e.Low != nil {
		code = f.record(e, []string{arr, f.binop(e, "add", off, lo), sub(hi), sub(limit)})
	}
	if len(conds) > 0 {
		c := conds[len(conds)-1]
		for i := len(conds) - 2; i >= 0; i-- {
			c = f.and(e, conds[i], c)
		}
		code = f.check(e, c, code)
	}
	for i := len(names) - 1; i >= 0; i-- {
		code = f.letin(e, names[i], values[i], code)
	}
	return f.letin(e, x, f.seq(e.X), code)
}

// makeSlice is `make([]T, n)` or `make([]T, n, c)`: a slice of `n` zeros, in a new array of
// `c` zeros. Go panics unless `0 <= n <= c`.
func (f *function) makeSlice(e *ast.CallExpr, ty types.Type) string {
	elem, isArray, ok := seqType(ty)
	if !ok || isArray {
		unsupported(e, "this `make` (only of a slice, for now)")
	}
	zero := f.node("int", e, "0")
	n := f.fresh("%n")
	nv := f.varRef(e.Args[1], n)
	if len(e.Args) == 2 {
		return f.letin(e, n, f.expr(e.Args[1]), f.record(e, []string{f.alloc(e, nv, elem), zero, nv, nv}))
	}
	c := f.fresh("%c")
	cv := f.varRef(e.Args[2], c)
	inside := f.and(e, f.binop(e, "le", zero, nv), f.binop(e, "le", nv, cv))
	code := f.check(e, inside, f.record(e, []string{f.alloc(e, cv, elem), zero, nv, cv}))
	return f.letin(e, n, f.expr(e.Args[1]), f.letin(e, c, f.expr(e.Args[2]), code))
}

// appendSlice is `append(s, v1, ..., vk)`: `s` with the values `v1`, ..., `vk` after its
// elements. They are written in the array of `s` if its capacity allows. Else the elements
// of `s` are copied first into a new array, of twice the capacity of `s`, or of the new
// length if it is more.
func (f *function) appendSlice(e *ast.CallExpr) string {
	if e.Ellipsis.IsValid() {
		unsupported(e, "`append(s, t...)` (for now)")
	}
	if len(e.Args) == 1 {
		return f.expr(e.Args[0])
	}
	elem, _, _ := seqType(f.info.Types[e].Type)
	num := func(i int) string { return f.node("int", e, atom(i)) }
	field := func(s string, i int) string { return f.sliceField(e, f.varRef(e, s), i) }
	s := f.fresh("%s")
	sv := f.varRef(e, s)
	// the values, computed after `s`
	var names, values []string
	for _, a := range e.Args[1:] {
		names = append(names, f.fresh("%v"))
		values = append(values, f.expr(a))
	}
	n := f.fresh("%n")
	nv := f.varRef(e, n)
	// the new array of capacity `%c`, with the elements of `s`
	c, a := f.fresh("%c"), f.fresh("%a")
	cv, av := f.varRef(e, c), f.varRef(e, a)
	twice := f.binop(e, "mul", num(2), field(s, sliceCap))
	copied := f.times(e, field(s, sliceLen), func(j string) string {
		return f.node("set", e, av, j, f.node("get", e, field(s, sliceArray), f.binop(e, "add", field(s, sliceOffset), j)))
	}, f.record(e, []string{av, num(0), field(s, sliceLen), cv}))
	grow := f.letin(e, c, f.ite(e, f.binop(e, "lt", twice, nv), nv, twice), f.letin(e, a, f.alloc(e, cv, elem), copied))
	// the values go after the elements of `s`, in the array of `%t`
	t := f.fresh("%t")
	code := f.record(e, []string{field(t, sliceArray), field(t, sliceOffset), nv, field(t, sliceCap)})
	for i := len(values) - 1; i >= 0; i-- {
		at := f.binop(e, "add", f.binop(e, "add", field(t, sliceOffset), field(s, sliceLen)), num(i))
		code = f.letin(e, "_", f.node("set", e, field(t, sliceArray), at, f.varRef(e, names[i])), code)
	}
	code = f.letin(e, t, f.ite(e, f.binop(e, "le", nv, field(s, sliceCap)), sv, grow), code)
	code = f.letin(e, n, f.binop(e, "add", field(s, sliceLen), num(len(values))), code)
	for i := len(values) - 1; i >= 0; i-- {
		code = f.letin(e, names[i], values[i], code)
	}
	return f.letin(e, s, f.expr(e.Args[0]), code)
}

// seq is the array or the slice `e`, without copying it: `a` in `a[i]`, `len(a)` or
// `a[i:j]`.
func (f *function) seq(e ast.Expr) string {
	if p, ok := f.place(e); ok {
		return p
	}
	return f.expr(e)
}

// place is the value of the variable, the field or the element `e`, without copying it, if
// `e` is one: `x`, `p.X` or `a[i]`.
func (f *function) place(e ast.Expr) (string, bool) {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return f.place(x.X)
	case *ast.Ident:
		return f.read(x), true
	case *ast.SelectorExpr:
		if i, ok := f.fieldIndex(x); ok {
			return f.node("field", x, atom(i), f.seq(x.X)), true
		}
	case *ast.IndexExpr:
		if _, isArray, ok := seqType(f.info.Types[x.X].Type); ok {
			if isArray {
				return f.node("get", x, f.seq(x.X), f.expr(x.Index)), true
			}
			return f.element(x, x, func(a, j string) string { return f.node("get", x, a, j) }), true
		}
	}
	return "", false
}

// seqLit is the array or the slice `e`: `[]int{1, 2}`, `[3]int{1, 2}`. Its elements
// after those of the text are zero.
func (f *function) seqLit(e *ast.CompositeLit, ty types.Type, elem types.Type, isArray bool) string {
	length := int64(len(e.Elts))
	if isArray {
		length = ty.Underlying().(*types.Array).Len()
	}
	values := make([]string, len(e.Elts))
	for i, el := range e.Elts {
		if _, ok := el.(*ast.KeyValueExpr); ok {
			unsupported(el, "an element with its index (for now)")
		}
		values[i] = f.expr(el)
	}
	a := f.fresh("%a")
	body := f.varRef(e, a)
	for i := len(values) - 1; i >= 0; i-- {
		el := e.Elts[i]
		set := f.node("set", el, f.varRef(el, a), f.node("int", el, atom(i)), values[i])
		body = f.letin(el, "_", set, body)
	}
	size := f.node("int", e, atom(length))
	if !isArray {
		body = f.record(e, []string{body, f.node("int", e, "0"), size, size})
	}
	return f.letin(e, a, f.alloc(e, size, elem), body)
}

// setIndex is the code of `a[i] = g(a[i])`, then `body`. `a` and `i` are computed once,
// before the new value.
func (f *function) setIndex(n ast.Node, ix *ast.IndexExpr, g func(old string) string, body string) string {
	if _, isArray, _ := seqType(f.info.Types[ix.X].Type); !isArray {
		return f.element(n, ix, func(a, j string) string {
			return f.letin(n, "_", f.node("set", n, a, j, g(f.node("get", ix, a, j))), body)
		})
	}
	a, i := f.fresh("%a"), f.fresh("%i")
	av, iv := f.varRef(ix.X, a), f.varRef(ix.Index, i)
	set := f.node("set", n, av, iv, g(f.node("get", ix, av, iv)))
	return f.letin(n, a, f.seq(ix.X), f.letin(n, i, f.expr(ix.Index), f.letin(n, "_", set, body)))
}

// index is `e` as an element `a[i]` of an array or a slice, if it is one.
func (f *function) index(e ast.Expr) (*ast.IndexExpr, bool) {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return f.index(x.X)
	case *ast.IndexExpr:
		if _, _, ok := seqType(f.info.Types[x.X].Type); ok {
			return x, true
		}
	}
	return nil, false
}

// record is the struct with the values `fields`, in the order of the fields.
func (t *translator) record(n ast.Node, fields []string) string {
	return t.node("record", n, fields...)
}

// fieldIndex is the index of the field that `e` reads, if `e` reads a field of a struct.
func (t *translator) fieldIndex(e *ast.SelectorExpr) (int, bool) {
	sel := t.info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal {
		return 0, false
	}
	if _, ok := sel.Recv().Underlying().(*types.Pointer); ok {
		unsupported(e, "a field through a pointer (for now)")
	}
	if len(sel.Index()) != 1 {
		unsupported(e, "a field of an embedded struct (for now)")
	}
	return sel.Index()[0], true
}

// structLit is the struct `e`: `Point{X: 1, Y: 2}` or `Point{1, 2}`. A field left out is
// zero. Go computes the values in the order of the text. If it isn't the order of the
// fields, the values go to new names first.
func (f *function) structLit(e *ast.CompositeLit, s *types.Struct) string {
	fields := make([]string, s.NumFields())
	var order []int
	for i, el := range e.Elts {
		j := i
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			el = kv.Value
			for k := range s.NumFields() {
				if s.Field(k).Name() == kv.Key.(*ast.Ident).Name {
					j = k
				}
			}
		}
		fields[j] = f.expr(el)
		order = append(order, j)
	}
	for i := range fields {
		if fields[i] == "" {
			fields[i] = f.zero(e, s.Field(i).Type())
		}
	}
	if slices.IsSorted(order) {
		return f.record(e, fields)
	}
	var defs []func(func() string) string
	for _, j := range order {
		tmp := f.fresh("%v")
		v := fields[j]
		defs = append(defs, func(body func() string) string { return f.letin(e, tmp, v, body()) })
		fields[j] = f.varRef(e, tmp)
	}
	return f.nest(defs, func() string { return f.record(e, fields) })
}

// root is the variable that `e`, the left side of `=`, changes: `p` for `p.X.Y`.
func (f *function) root(e ast.Expr) (*ast.Ident, bool) {
	if m, ok := f.pkgMember(e); ok {
		return m, true
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return f.root(e.X)
	case *ast.Ident:
		return e, true
	case *ast.SelectorExpr:
		if _, ok := f.fieldIndex(e); ok {
			return f.root(e.X)
		}
	}
	return nil, false
}

// lvalue is the variable that `e`, the left side of `=`, changes: a local or a global
// variable, or a field of one.
func (f *function) lvalue(e ast.Expr) *ast.Ident {
	id, ok := f.root(e)
	if !ok {
		unsupported(e, "this left side of `=` (only a variable or a field, for now)")
	}
	return id
}

// update is the new value of the variable `lvalue(e)` when `e` gets the value `v`:
// `setField p i v` for `p.X`.
func (f *function) update(e ast.Expr, v string) string {
	if _, ok := f.pkgMember(e); ok {
		return v
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return f.update(e.X, v)
	case *ast.SelectorExpr:
		i, _ := f.fieldIndex(e)
		return f.update(e.X, f.node("setField", e, atom(i), f.expr(e.X), v))
	}
	return v
}

// read is the value of the name `id`: `x` for a local, `!x` for a global variable.
func (f *function) read(id *ast.Ident) string {
	if x, ok := f.globals[f.info.ObjectOf(id)]; ok {
		return f.node("deref", id, f.varRef(id, x))
	}
	return f.varRef(id, f.local(id))
}

// store is the code that gives the value `v` to the left side `l` of `=`, then `body`:
// `let x = v in body` for a local, `x := v; body` for a global variable. For a field
// `x.X`, `x` gets `setField x i v`. For an element `a[i]`, it is `a.(i) <- v; body`.
func (f *function) store(n ast.Node, l ast.Expr, v, body string) string {
	if ix, ok := f.index(l); ok {
		return f.setIndex(n, ix, func(string) string { return v }, body)
	}
	id := f.lvalue(l)
	v = f.update(l, v)
	if x, ok := f.globals[f.info.ObjectOf(id)]; ok {
		return f.letin(n, "_", f.node("assign", n, f.varRef(id, x), v), body)
	}
	return f.letin(n, f.local(id), v, body)
}

var assignOps = map[token.Token]token.Token{
	token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
	token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM, token.AND_ASSIGN: token.AND,
	token.OR_ASSIGN: token.OR, token.XOR_ASSIGN: token.XOR, token.AND_NOT_ASSIGN: token.AND_NOT,
	token.SHL_ASSIGN: token.SHL, token.SHR_ASSIGN: token.SHR,
}

// assign is the code of `x := e`, `x = e`, `a, b = e1, e2` or `x op= e`, then of `next`.
func (f *function) assign(s *ast.AssignStmt, next func() string) string {
	if len(s.Lhs) != len(s.Rhs) {
		unsupported(s, "this assignment (for now)")
	}
	if op, ok := assignOps[s.Tok]; ok {
		newValue := func(old string) string {
			return f.arithOp(s, op, f.info.Types[s.Lhs[0]].Type, old, f.expr(s.Rhs[0]))
		}
		// `a[i] op= e` computes `i` once
		if ix, ok := f.index(s.Lhs[0]); ok {
			return f.setIndex(s, ix, newValue, next())
		}
		return f.store(s, s.Lhs[0], newValue(f.expr(s.Lhs[0])), next())
	}
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		unsupported(s, "this operator (for now)")
	}
	// the values are computed before the assignments: `x := x + 1` reads the `x` outside
	values := make([]string, len(s.Rhs))
	for i, r := range s.Rhs {
		values[i] = f.expr(r)
	}
	var defs []func(func() string) string
	if len(values) > 1 {
		// `a, b = b, a`: the values go to new names first, so that the second value
		// doesn't read the new `a`
		for i, r := range s.Rhs {
			tmp := f.fresh("%v")
			v := values[i]
			defs = append(defs, func(body func() string) string {
				return f.letin(r, tmp, v, body())
			})
			values[i] = f.varRef(r, tmp)
		}
	}
	for i, l := range s.Lhs {
		v := values[i]
		// `_ = e` computes `e`, which may fail, and drops its value
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" {
			defs = append(defs, func(body func() string) string {
				return f.letin(l, "_", v, body())
			})
			continue
		}
		if id, ok := l.(*ast.Ident); ok && s.Tok == token.DEFINE && f.info.Defs[id] != nil {
			defs = append(defs, func(body func() string) string {
				x := f.define(id)
				return f.letin(id, x, v, body())
			})
			continue
		}
		// `=`, or `:=` on a local defined before
		defs = append(defs, func(body func() string) string {
			return f.store(l, l, v, body())
		})
	}
	return f.nest(defs, next)
}

// forLoop is the code of the loop `s`, then of `next`:
// `init; let %k = fun xs -> next in let rec %loop xs = if c then body else %k xs in
// %loop xs`, where `xs` are the locals that the loop assigns. The body ends with the
// post statement, then `%loop xs`.
func (f *function) forLoop(s *ast.ForStmt, label types.Object, next func() string) string {
	var init []ast.Stmt
	if s.Init != nil {
		init = []ast.Stmt{s.Init}
	}
	// the code of the loop, after `init`
	loop := func() string {
		vars := f.assigned(s.Body.Pos(), s.Body, s.Post)
		return f.join(s, vars, next, func(after string) string {
			name := f.fresh("%loop")
			f.loopTys = append(f.loopTys, f.loopTypes(s, name, vars))
			if invs := f.invariants(s, s.Body); len(invs) > 0 {
				f.loopInvs = append(f.loopInvs, list(append([]string{str(name)}, invs...)...))
			} else {
				// `spec` puts the invariants of the loop there
				f.bareLoops = append(f.bareLoops, atom(f.offset(s.Pos())))
			}
			again := f.callWith(s, name, vars)
			cont := again
			if s.Post != nil {
				cont = f.stmts([]ast.Stmt{s.Post}, again)
			}
			f.loops = append(f.loops, loopJumps{brk: after, cont: cont, label: label, loop: true})
			body := f.stmts(s.Body.List, cont)
			f.loops = f.loops[:len(f.loops)-1]
			if s.Cond != nil {
				body = f.ite(s, f.expr(s.Cond), body, after)
			}
			ps := f.params(vars)
			return f.node("letrec", s, str(name), str(ps[0]), f.lams(s, ps[1:], body), again)
		})
	}
	if len(init) == 0 {
		return loop()
	}
	// `init` defines the locals of the loop: the loop is its continuation
	return f.stmtsThen(init, loop)
}

// stmtsThen is the code of the simple statements `ss`, then of `k`, which is translated
// after them, so that it sees the locals that they define.
func (f *function) stmtsThen(ss []ast.Stmt, k func() string) string {
	if len(ss) == 0 {
		return k()
	}
	switch s := ss[0].(type) {
	case *ast.AssignStmt:
		return f.assign(s, func() string { return f.stmtsThen(ss[1:], k) })
	}
	unsupported(ss[0], "this statement (for now)")
	return ""
}

// translateFunc is the item of the function `d`, and the hints of its parameters.
func (t *translator) translateFunc(d *ast.FuncDecl, head string) (string, []string) {
	f := &function{translator: t, decl: d, names: map[types.Object]string{}, used: t.globalNames()}
	sig := t.info.Defs[d.Name].(*types.Func).Type().(*types.Signature)
	if sig.Results().Len() > 1 {
		unsupported(d.Type.Results, "several results (for now)")
	}
	if d.Type.TypeParams != nil {
		unsupported(d.Type.TypeParams, "generic functions (for now)")
	}
	var params []*ast.Ident
	for _, field := range d.Type.Params.List {
		if len(field.Names) == 0 {
			unsupported(field, "a parameter without a name")
		}
		params = append(params, field.Names...)
	}
	names := make([]string, len(params))
	for i, p := range params {
		names[i] = f.define(p)
	}
	// a named result `r` starts as the zero of its type: `let r = 0 in body`
	var named *ast.Ident
	if rs := d.Type.Results; rs != nil && len(rs.List) == 1 && len(rs.List[0].Names) == 1 {
		named = rs.List[0].Names[0]
	}
	var resultName string
	if named != nil {
		f.result = f.info.Defs[named]
		if named.Name == "_" {
			// the result `_` can't be named in the code: `return` gives its zero
			resultName = f.fresh("%named")
			f.names[f.result] = resultName
		} else {
			resultName = f.define(named)
		}
	}
	// a function without a result ends with `()`
	code := f.stmts(d.Body.List, t.unit(d.Body))
	if named != nil {
		code = t.letin(d.Body, resultName, f.zero(named, f.result.Type()), code)
	}
	// a stub `{ panic(...) }` is `assert false` with the bytes of the whole body: `synth`
	// replaces them by the new body
	if f.isStub(d.Body) {
		code = t.node("assert", d.Body, t.node("bool", d.Body, "false"))
	}
	var hints []string
	var paramTypes []string
	for i := len(params) - 1; i >= 1; i-- {
		code = t.lam(d, names[i], code)
	}
	var facts []string
	for i, p := range params {
		ty := t.info.Defs[p].Type()
		hints = append(hints, list(t.at(d), str(names[i]), machineType(p, ty)))
		paramTypes = append(paramTypes, machineType(p, ty))
		facts = append(facts, typeFacts(list("var", str(names[i])), ty)...)
	}
	first := "_"
	if len(params) > 0 {
		first = names[0]
	}
	var result types.Type
	if sig.Results().Len() == 1 {
		result = sig.Results().At(0).Type()
	}
	// the contract, then the information about the function
	byName := map[string]types.Object{}
	for _, p := range params {
		byName[p.Name] = t.info.Defs[p]
	}
	var extras []string
	goName := ""
	if named != nil && named.Name != "_" {
		goName = named.Name
	}
	if c, ok := f.contract(d, byName, goName, result); ok {
		extras = append(extras, c)
	}
	info := []string{"info", list(append([]string{"params"}, paramTypes...)...), list("result", machineType(d, result))}
	if len(facts) > 0 {
		info = append(info, list(append([]string{"facts"}, facts...)...))
	}
	extras = append(extras, list(append(info, f.bodyInfo()...)...))
	name := str(t.name(t.info.Defs[d.Name]))
	if head == "let" {
		return list(append([]string{"let", name, t.lam(d, first, code)}, extras...)...), hints
	}
	// the code has the bytes of the whole function: the hint of the first parameter is
	// keyed by them. `code` starts with `(KIND START STOP`.
	parts := strings.SplitN(code, " ", 4)
	code = parts[0] + " " + t.at(d) + " " + parts[3]
	return list(append([]string{head, name, str(first), code}, extras...)...), hints
}

// groups is the groups of mutually recursive functions, each group after the groups whose
// functions it calls (Tarjan's algorithm). The functions of a group are in the order of
// the file.
func (t *translator) groups(decls []*ast.FuncDecl) [][]*ast.FuncDecl {
	index := map[*ast.FuncDecl]int{}
	low := map[*ast.FuncDecl]int{}
	order := map[*ast.FuncDecl]int{}
	for i, d := range decls {
		order[d] = i
	}
	var stack []*ast.FuncDecl
	onStack := map[*ast.FuncDecl]bool{}
	var groups [][]*ast.FuncDecl
	var visit func(d *ast.FuncDecl)
	visit = func(d *ast.FuncDecl) {
		n := len(index)
		index[d], low[d] = n, n
		stack = append(stack, d)
		onStack[d] = true
		for _, g := range t.calls[d] {
			if _, seen := index[g]; !seen {
				visit(g)
				low[d] = min(low[d], low[g])
			} else if onStack[g] {
				low[d] = min(low[d], index[g])
			}
		}
		if low[d] == n {
			i := len(stack) - 1
			for stack[i] != d {
				i--
			}
			group := append([]*ast.FuncDecl{}, stack[i:]...)
			for _, g := range group {
				onStack[g] = false
			}
			stack = stack[:i]
			sort.Slice(group, func(a, b int) bool { return order[group[a]] < order[group[b]] })
			groups = append(groups, group)
		}
	}
	for _, d := range decls {
		if _, seen := index[d]; !seen {
			visit(d)
		}
	}
	return groups
}

// osPackage is the package `os`, with only `Exit`: the frontend doesn't read the
// standard library.
func osPackage() *types.Package {
	pkg := types.NewPackage("os", "os")
	code := types.NewVar(token.NoPos, pkg, "code", types.Typ[types.Int])
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(code), nil, false)
	pkg.Scope().Insert(types.NewFunc(token.NoPos, pkg, "Exit", sig))
	pkg.MarkComplete()
	return pkg
}

// importer gives the packages of the module checked so far, and `os`.
type importer map[string]*types.Package

func (imp importer) Import(path string) (*types.Package, error) {
	if path == "os" {
		return osPackage(), nil
	}
	if p, ok := imp[path]; ok {
		return p, nil
	}
	return nil, fmt.Errorf("DIVA doesn't support the package %q (only `os`, for `os.Exit`)", path)
}

// program is the S-expression of the program of the packages `srcs`, each after those it
// imports: the package `main` is the last one.
func program(fset *token.FileSet, srcs []*source) string {
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Defs:       map[*ast.Ident]types.Object{},
		Uses:       map[*ast.Ident]types.Object{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	t := &translator{fset: fset, info: info, funcs: map[*types.Func]*ast.FuncDecl{}, calls: map[*ast.FuncDecl][]*ast.FuncDecl{},
		pkgs: map[*types.Package]string{}, base: map[*token.File]int{}, annots: map[line]*ast.CommentGroup{},
		annotUsed: map[*ast.CommentGroup]bool{}}
	t.globals = map[types.Object]string{}
	checked := importer{}
	var files []*ast.File
	for _, src := range srcs {
		conf := types.Config{Importer: checked}
		pkg, err := conf.Check(src.path, fset, src.files, info)
		if err != nil {
			if te, ok := err.(types.Error); ok {
				panic(unsupportedError{te.Pos, te.Msg})
			}
			panic(unsupportedError{src.files[0].Pos(), err.Error()})
		}
		checked[src.path] = pkg
		t.pkgs[pkg] = src.name
		t.pkg = pkg
		files = append(files, src.files...)
	}
	// the files are one text, each after the previous one, with a newline at its end
	at := 0
	var all []ast.Decl
	for _, file := range files {
		tf := fset.File(file.Pos())
		t.base[tf] = at
		at += tf.Size()
		if src := sourceText[tf.Name()]; len(src) > 0 && src[len(src)-1] != '\n' {
			at++
		}
		t.annotations(file)
		all = append(all, file.Decls...)
	}
	// the items of the global variables
	var vars []string
	var decls []*ast.FuncDecl
	var main *ast.FuncDecl
	for _, d := range all {
		switch d := d.(type) {
		case *ast.FuncDecl:
			if d.Recv != nil {
				unsupported(d, "methods (for now)")
			}
			t.funcs[info.Defs[d.Name].(*types.Func)] = d
			decls = append(decls, d)
			if d.Name.Name == "main" && info.Defs[d.Name].Pkg() == t.pkg {
				main = d
			}
		case *ast.GenDecl:
			if d.Tok == token.VAR {
				vars = append(vars, t.globalVars(d)...)
			} else if d.Tok != token.IMPORT && d.Tok != token.CONST && d.Tok != token.TYPE {
				unsupported(d, "this declaration (only functions, types, constants and variables, for now)")
			}
		}
	}
	// the calls of each function
	for _, d := range decls {
		ast.Inspect(d.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				if id, ok := c.Fun.(*ast.Ident); ok {
					if fn, ok := info.Uses[id].(*types.Func); ok && t.funcs[fn] != nil {
						t.calls[d] = append(t.calls[d], t.funcs[fn])
					}
				}
			}
			return true
		})
	}
	items := append([]string{"program"}, vars...)
	var hints []string
	for _, group := range t.groups(decls) {
		for k, d := range group {
			if d == main {
				if len(group) > 1 {
					unsupported(d.Name, "`main` in mutually recursive functions")
				}
				continue
			}
			head := "let"
			if k+1 < len(group) {
				head = "letand"
			} else if len(group) > 1 || contains(t.calls[d], d) {
				head = "letrec"
			}
			item, h := t.translateFunc(d, head)
			items = append(items, item)
			hints = append(hints, h...)
		}
	}
	items = append(items, list(append([]string{"types"}, hints...)...))
	if main != nil {
		f := &function{translator: t, decl: main, names: map[types.Object]string{}, used: t.globalNames(), main: true}
		code := f.stmts(main.Body.List, t.unit(main.Body))
		items = append(items, list("expr", code, list(append([]string{"info"}, f.bodyInfo()...)...)))
	}
	t.checkAnnotations()
	return list(items...)
}

func contains(ds []*ast.FuncDecl, d *ast.FuncDecl) bool {
	for _, e := range ds {
		if e == d {
			return true
		}
	}
	return false
}

// errorMessage is the error `msg` at `pos`, as DIVA prints its messages: `path:line:col:
// msg`, then the line, and `^` under the column.
func errorMessage(fset *token.FileSet, pos token.Pos, msg string) string {
	p := fset.Position(pos)
	lines := strings.Split(string(sourceText[p.Filename]), "\n")
	line := ""
	if p.Line >= 1 && p.Line <= len(lines) {
		line = lines[p.Line-1]
	}
	num := atom(p.Line)
	width := max(len(num), 4)
	pad := strings.Repeat(" ", max(p.Column-1, 0))
	return fmt.Sprintf("%s:%d:%d: %s\n%s%s | %s\n%s| %s^", p.Filename, p.Line, p.Column, msg,
		strings.Repeat(" ", width+1-len(num)), num, line, strings.Repeat(" ", width+2), pad)
}

func main() {
	args := os.Args[1:]
	files := false
	for len(args) > 0 && strings.HasPrefix(args[0], "--") {
		switch args[0] {
		case "--wrap":
			wrap = true
		case "--files":
			files = true
		default:
			fail("unknown option " + args[0])
		}
		args = args[1:]
	}
	if len(args) == 0 {
		fail("usage: go-frontend [--wrap] [--files] FILE.go... | DIR | go.mod")
	}
	fset := token.NewFileSet()
	defer func() {
		if r := recover(); r != nil {
			u, ok := r.(unsupportedError)
			if !ok {
				panic(r)
			}
			fail(errorMessage(fset, u.pos, u.msg))
		}
	}()
	srcs := load(fset, args)
	if files {
		paths := []string{"files"}
		for _, src := range srcs {
			for _, f := range src.files {
				paths = append(paths, str(fset.File(f.Pos()).Name()))
			}
		}
		fmt.Println(list(paths...))
		return
	}
	fmt.Println(program(fset, srcs))
}

// ends is true if the statement `s` always ends its code: it returns, jumps, or stops the
// program, so the statements after it never run.
func (f *function) ends(s ast.Stmt) bool {
	switch s := s.(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return true
	case *ast.BlockStmt:
		return len(s.List) > 0 && f.ends(s.List[len(s.List)-1])
	case *ast.IfStmt:
		return s.Else != nil && f.ends(s.Body) && f.ends(s.Else)
	case *ast.ExprStmt:
		c, ok := s.X.(*ast.CallExpr)
		return ok && (f.isBuiltin(c, "panic") || f.isExit(c))
	}
	return false
}

// isFallthrough is true if `s` is `fallthrough`.
func isFallthrough(s ast.Stmt) bool {
	b, ok := s.(*ast.BranchStmt)
	return ok && b.Tok == token.FALLTHROUGH
}

// isStub is true if the body `b` is only `panic(...)`: the function has no code yet.
func (f *function) isStub(b *ast.BlockStmt) bool {
	if len(b.List) != 1 {
		return false
	}
	s, ok := b.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	c, ok := s.X.(*ast.CallExpr)
	return ok && f.isBuiltin(c, "panic")
}

// rangeLoop is the code of `for i := range n { body }` or `for i, v := range s { body }`,
// then of `next`. `n`, or the array or slice `s` and its length, are computed once, and a
// counter `%i` goes from `0` to `n - 1`. Each iteration starts with `let i = %i` and
// `let v = s[%i]`: a write to `i` in the body doesn't change the next iteration, as in Go.
// In an invariant of the loop, `i` is the counter.
func (f *function) rangeLoop(s *ast.RangeStmt, label types.Object, next func() string) string {
	ty := f.info.Types[s.X].Type
	elem, isArray, isSeq := seqType(ty)
	if _, _, ok := intType(ty); !ok && !isSeq {
		unsupported(s.X, "`range` over this (only over an integer, an array or a slice, for now)")
	}
	if (s.Key != nil || s.Value != nil) && s.Tok != token.DEFINE {
		unsupported(s, "this `range` (only with `:=`, for now)")
	}
	// the local that `e` defines, `nil` for `_` or without `e`
	defined := func(e ast.Expr) types.Object {
		if e == nil {
			return nil
		}
		return f.info.Defs[e.(*ast.Ident)]
	}
	key, value := defined(s.Key), defined(s.Value)
	// the counter of a slice is an `int`
	counterTy := ty
	if isSeq {
		counterTy = types.Typ[types.Int]
	}
	// the array or the slice, computed once
	arr := ""
	if isSeq {
		arr = f.fresh("%s")
	}
	end := f.fresh("%n")
	vars := f.assigned(s.Body.Pos(), s.Body)
	loop := f.join(s, vars, next, func(after string) string {
		name := f.fresh("%loop")
		counter := f.fresh("%i")
		// the loop function gets the counter, then the locals that the body assigns
		call := func(i string) string {
			code := f.app(s, f.varRef(s, name), i)
			for _, v := range vars {
				code = f.app(s, code, f.varRef(s, f.names[v]))
			}
			return code
		}
		tys := []string{str(name), machineType(s.X, counterTy)}
		for _, v := range vars {
			tys = append(tys, machineType(s, v.Type()))
		}
		f.loopTys = append(f.loopTys, list(tys...))
		// in an invariant, `i` is the counter
		if key != nil {
			f.names[key] = counter
		}
		if invs := f.invariants(s, s.Body); len(invs) > 0 {
			f.loopInvs = append(f.loopInvs, list(append([]string{str(name)}, invs...)...))
		} else {
			// `spec` puts the invariants of the loop there
			f.bareLoops = append(f.bareLoops, atom(f.offset(s.Pos())))
		}
		i := f.varRef(s, counter)
		// `%i + 1` doesn't overflow: `%i < %n`
		again := call(f.binop(s, "add", i, f.node("int", s, "1")))
		f.loops = append(f.loops, loopJumps{brk: after, cont: again, label: label, loop: true})
		var kx, vx string
		if key != nil {
			kx = f.fresh(key.Name())
			f.names[key] = kx
		}
		if value != nil {
			vx = f.fresh(value.Name())
			f.names[value] = vx
		}
		body := f.stmts(s.Body.List, again)
		if value != nil {
			get := f.node("get", s, f.varRef(s, arr), i)
			if !isArray {
				sv := f.varRef(s, arr)
				get = f.node("get", s, f.sliceField(s, sv, sliceArray), f.binop(s, "add", f.sliceField(s, sv, sliceOffset), i))
			}
			body = f.letin(s, vx, f.copyOf(s, elem, get), body)
		}
		if key != nil {
			body = f.letin(s, kx, i, body)
		}
		f.loops = f.loops[:len(f.loops)-1]
		body = f.ite(s, f.binop(s, "lt", i, f.varRef(s, end)), body, after)
		return f.node("letrec", s, str(name), str(counter), f.lams(s, f.lamParams(vars), body), call(f.node("int", s, "0")))
	})
	if isSeq {
		length := f.node("len", s, f.varRef(s, arr))
		if !isArray {
			length = f.sliceField(s, f.varRef(s, arr), sliceLen)
		}
		// with a value, Go reads the elements of an array from a copy made before the loop
		x := f.seq(s.X)
		if isArray && value != nil {
			x = f.copyOf(s.X, ty, x)
		}
		return f.letin(s, arr, x, f.letin(s, end, length, loop))
	}
	return f.letin(s, end, f.expr(s.X), loop)
}

// lamParams is the names of the locals `vars`: the parameters of a loop function after
// its counter. None if `vars` is empty.
func (f *function) lamParams(vars []types.Object) []string {
	xs := make([]string, len(vars))
	for i, v := range vars {
		xs[i] = f.names[v]
	}
	return xs
}

// globalVars is the items of the global variables that `d` declares: `let x = ref v`,
// where `v` is the value of `x`, or the zero of its type. The value must be a constant:
// Go computes the values in the order of their uses, which DIVA doesn't follow yet.
func (t *translator) globalVars(d *ast.GenDecl) []string {
	f := &function{translator: t, names: map[types.Object]string{}, used: map[string]int{}}
	var items []string
	for _, spec := range d.Specs {
		s := spec.(*ast.ValueSpec)
		if len(s.Values) != 0 && len(s.Values) != len(s.Names) {
			unsupported(s, "this declaration (for now)")
		}
		for i, id := range s.Names {
			obj := t.info.Defs[id]
			if id.Name == "_" || obj == nil {
				unsupported(id, "this name")
			}
			v := f.zero(id, obj.Type())
			if len(s.Values) > 0 {
				if t.info.Types[s.Values[i]].Value == nil {
					unsupported(s.Values[i], "this value of a global variable (only a constant, for now)")
				}
				v = f.expr(s.Values[i])
			}
			t.globals[obj] = t.name(obj)
			info := list("info", list("result", list("ref", machineType(id, obj.Type()))))
			items = append(items, list("let", str(t.name(obj)), t.node("ref", s, v), info))
		}
	}
	return items
}

// globalNames is the names of the global variables, which the locals don't get: a local
// `x` would hide the global variable `x` in the code after its block.
func (t *translator) globalNames() map[string]int {
	used := map[string]int{}
	for _, x := range t.globals {
		used[x] = 1
	}
	return used
}
