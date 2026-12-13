// The annotations: the comments `//@ requires e` and `//@ ensures e` just before a
// function, and `//@ invariant e` just before a loop. In an `ensures`, `result` is the
// result of the function, also named by its name if it has one (`func f() (r int)`). An
// invariant holds each time the loop tests its condition.
package main

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// resultName is the name in DIVA of the result of a function, in its contract.
const resultName = "%result"

// clause is a line `//@ KIND e`. `start` is the byte of the file where `e` starts.
type clause struct {
	kind  string
	text  string
	start int
}

// annotations is the comments with a line `//@`, by the line of their last comment.
func annotations(fset *token.FileSet, file *ast.File) map[int]*ast.CommentGroup {
	groups := map[int]*ast.CommentGroup{}
	for _, g := range file.Comments {
		for _, c := range g.List {
			if strings.HasPrefix(c.Text, "//@") {
				groups[fset.Position(g.End()).Line] = g
				break
			}
		}
	}
	return groups
}

// checkAnnotations stops at the first line `//@` that is neither before a function nor
// before a loop.
func (t *translator) checkAnnotations() {
	var lines []int
	for line := range t.annots {
		if !t.annotUsed[t.annots[line]] {
			lines = append(lines, line)
		}
	}
	if len(lines) == 0 {
		return
	}
	for _, c := range t.annots[slices.Min(lines)].List {
		if strings.HasPrefix(c.Text, "//@") {
			panic(unsupportedError{c.Pos(), "a line `//@` must be just before a function (`requires`, `ensures`) or a loop (`invariant`)"})
		}
	}
}

// clauses is the lines `//@ KIND e` of the comment `doc`, whose kinds must be in `kinds`.
func (t *translator) clauses(doc *ast.CommentGroup, kinds ...string) []clause {
	if doc == nil {
		return nil
	}
	t.annotUsed[doc] = true
	var cs []clause
	for _, c := range doc.List {
		rest, ok := strings.CutPrefix(c.Text, "//@")
		if !ok {
			continue
		}
		trimmed := strings.TrimLeft(rest, " \t")
		at := t.fset.Position(c.Slash).Offset + len("//@") + len(rest) - len(trimmed)
		kind, e, _ := strings.Cut(trimmed, " ")
		if !slices.Contains(kinds, kind) {
			unsupported(c, "this line `//@` here (only `"+strings.Join(kinds, "`, `")+"`)")
		}
		cs = append(cs, clause{kind, e, at + len(kind) + 1})
	}
	return cs
}

// clauseTerm is the bytes of the expression of the clause `c`, and its term. `r` gives
// the names.
func (t *translator) clauseTerm(c clause, r termReader) (int, int, string) {
	r.file = t.tokFile
	r.start = c.start
	// the expression is parsed alone: its byte `i` is the byte `c.start + i` of the file
	r.local = token.NewFileSet()
	e, err := parser.ParseExprFrom(r.local, "", c.text, 0)
	if err != nil {
		pos, msg := c.start, err.Error()
		if errs, ok := err.(scanner.ErrorList); ok && len(errs) > 0 {
			pos, msg = c.start+errs[0].Pos.Offset, errs[0].Msg
		}
		panic(unsupportedError{r.file.Pos(pos), "the " + c.kind + " can't be read: " + msg})
	}
	return r.offset(e.Pos()), r.offset(e.End()), r.term(e)
}

// contract is `(contract "%result" (requires START STOP TERM) ... (ensures ...) ...)`, the
// contract of `d`, if it has one. `names` is the name in DIVA of each parameter. `named`
// is the name of the result in Go, if it has one: an `ensures` may use it for `result`.
func (t *translator) contract(d *ast.FuncDecl, names map[string]string, named string) (string, bool) {
	cs := t.clauses(d.Doc, "requires", "ensures")
	if len(cs) == 0 {
		return "", false
	}
	if _, ok := names["result"]; ok {
		unsupported(d.Name, "a contract on a function with a parameter `result`")
	}
	items := []string{"contract", str(resultName)}
	for _, c := range cs {
		ensures := c.kind == "ensures"
		lookup := func(x string) (string, bool) {
			if ensures && named != "" && x == named {
				return resultName, true
			}
			n, ok := names[x]
			return n, ok
		}
		r := termReader{names: lookup, what: "a parameter of the function", ensures: ensures}
		start, stop, term := t.clauseTerm(c, r)
		items = append(items, list(c.kind, atom(start), atom(stop), term))
	}
	return list(items...), true
}

// invariants is the terms of the lines `//@ invariant e` just before the loop `s`, whose
// body is `body`. They may name the locals in scope at the start of `body`.
func (f *function) invariants(s ast.Node, body *ast.BlockStmt) []string {
	g := f.annots[f.fset.Position(s.Pos()).Line-1]
	if g == nil {
		return nil
	}
	scope := f.pkg.Scope().Innermost(body.Pos())
	lookup := func(x string) (string, bool) {
		_, obj := scope.LookupParent(x, body.Pos())
		n, ok := f.names[obj]
		return n, ok
	}
	var terms []string
	for _, c := range f.clauses(g, "invariant") {
		_, _, term := f.clauseTerm(c, termReader{names: lookup, what: "a local here"})
		terms = append(terms, term)
	}
	return terms
}

// loopTypes is `("%loop" TYPE ...)`: the loop `name`, with the types of its parameters,
// the locals `vars`.
func (f *function) loopTypes(n ast.Node, name string, vars []types.Object) string {
	tys := []string{str(name)}
	if len(vars) == 0 {
		tys = append(tys, "unit")
	}
	for _, v := range vars {
		tys = append(tys, machineType(n, v.Type()))
	}
	return list(tys...)
}

// termReader reads the expression of a clause, parsed alone in `local`.
type termReader struct {
	file  *token.File
	local *token.FileSet
	start int
	names func(string) (string, bool)
	// what the names may be, for the error on another name
	what    string
	ensures bool
}

// offset is the byte of the file at the position `p` of the expression.
func (r *termReader) offset(p token.Pos) int {
	return r.start + r.local.Position(p).Offset
}

// fail stops at the node `n` of the expression, with the message `msg`.
func (r *termReader) fail(n ast.Node, msg string) {
	panic(unsupportedError{r.file.Pos(r.offset(n.Pos())), msg})
}

// term is the term of `e`: `(int n)`, `(var "x")`, `(binop OP a b)`, `(and a b)`, ...
func (r *termReader) term(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return r.term(e.X)
	case *ast.BasicLit:
		if e.Kind == token.INT {
			return list("int", constant.MakeFromLiteral(e.Value, e.Kind, 0).ExactString())
		}
	case *ast.Ident:
		if e.Name == "true" || e.Name == "false" {
			return list("bool", e.Name)
		}
		if e.Name == "result" && r.ensures {
			return list("var", str(resultName))
		}
		if x, ok := r.names(e.Name); ok {
			return list("var", str(x))
		}
		if e.Name == "result" {
			r.fail(e, "`result` is the result of the function: only an `ensures` can use it")
		}
		r.fail(e, "`"+e.Name+"` isn't "+r.what)
	case *ast.UnaryExpr:
		switch e.Op {
		case token.SUB:
			return list("binop", "sub", list("int", "0"), r.term(e.X))
		case token.NOT:
			return list("not", r.term(e.X))
		}
	case *ast.BinaryExpr:
		a, b := r.term(e.X), r.term(e.Y)
		switch e.Op {
		case token.LAND:
			return list("and", a, b)
		case token.LOR:
			return list("or", a, b)
		}
		if op, ok := cmp[e.Op]; ok {
			return list("binop", op, a, b)
		}
		if op, ok := arith[e.Op]; ok {
			return list("binop", op, a, b)
		}
	}
	r.fail(e, "DIVA doesn't support this expression in a contract (for now)")
	return ""
}

// bodyInfo is the fields `joins`, `loops`, `invariants` and `bareLoops` of the `info` of
// the function. `analyze` diagnoses the body of a join function where it is defined, not
// at its calls.
func (f *function) bodyInfo() []string {
	return []string{
		list(append([]string{"joins"}, f.joins...)...),
		list(append([]string{"loops"}, f.loopTys...)...),
		list(append([]string{"invariants"}, f.loopInvs...)...),
		list(append([]string{"bareLoops"}, f.bareLoops...)...),
	}
}
