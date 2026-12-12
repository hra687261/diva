// The contracts of the functions: the comments `//@ requires e` and `//@ ensures e` just
// before a function. In an `ensures`, `result` is the result of the function.
package main

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"strings"
)

// resultName is the name in DIVA of the result of a function, in its contract.
const resultName = "%result"

// clause is a line `//@ KIND e` of a contract. `start` is the byte of the file where `e`
// starts.
type clause struct {
	kind  string
	text  string
	start int
}

// clauses is the lines `//@ requires e` and `//@ ensures e` of the comment `doc`.
func (t *translator) clauses(doc *ast.CommentGroup) []clause {
	if doc == nil {
		return nil
	}
	var cs []clause
	for _, c := range doc.List {
		rest, ok := strings.CutPrefix(c.Text, "//@")
		if !ok {
			continue
		}
		trimmed := strings.TrimLeft(rest, " \t")
		at := t.fset.Position(c.Slash).Offset + len("//@") + len(rest) - len(trimmed)
		kind, e, _ := strings.Cut(trimmed, " ")
		if kind != "requires" && kind != "ensures" {
			unsupported(c, "this comment `//@` (only `requires` and `ensures`, for now)")
		}
		cs = append(cs, clause{kind, e, at + len(kind) + 1})
	}
	return cs
}

// contract is `(contract "%result" (requires START STOP TERM) ... (ensures ...) ...)`, the
// contract of `d`, if it has one. `names` is the name in DIVA of each parameter.
func (t *translator) contract(d *ast.FuncDecl, names map[string]string) (string, bool) {
	cs := t.clauses(d.Doc)
	if len(cs) == 0 {
		return "", false
	}
	if _, ok := names["result"]; ok {
		unsupported(d.Name, "a contract on a function with a parameter `result`")
	}
	file := t.fset.File(d.Pos())
	items := []string{"contract", str(resultName)}
	for _, c := range cs {
		// the expression is parsed alone: its byte `i` is the byte `c.start + i` of the file
		local := token.NewFileSet()
		e, err := parser.ParseExprFrom(local, "", c.text, 0)
		if err != nil {
			pos, msg := c.start, err.Error()
			if errs, ok := err.(scanner.ErrorList); ok && len(errs) > 0 {
				pos, msg = c.start+errs[0].Pos.Offset, errs[0].Msg
			}
			panic(unsupportedError{file.Pos(pos), "the contract can't be read: " + msg})
		}
		r := &termReader{file: file, local: local, start: c.start, names: names, ensures: c.kind == "ensures"}
		items = append(items, list(c.kind, atom(r.offset(e.Pos())), atom(r.offset(e.End())), r.term(e)))
	}
	return list(items...), true
}

// termReader reads the expression of a clause, parsed alone in `local`.
type termReader struct {
	file    *token.File
	local   *token.FileSet
	start   int
	names   map[string]string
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
		if x, ok := r.names[e.Name]; ok {
			return list("var", str(x))
		}
		if e.Name == "result" {
			r.fail(e, "`result` is the result of the function: only an `ensures` can use it")
		}
		r.fail(e, "`"+e.Name+"` isn't a parameter of the function")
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
