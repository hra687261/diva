package main

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
)

// source is a package of the program: its import path, its folder in the module (`""`
// for the folder of `go.mod`), and its files.
type source struct {
	path, name string
	files      []*ast.File
}

// sourceText is the text of each file read, by its path.
var sourceText = map[string][]byte{}

// fail prints `err` and stops.
func fail(err any) {
	fmt.Fprintln(os.Stderr, err)
	os.Exit(2)
}

// parseFile reads and parses the file `path`.
func parseFile(fset *token.FileSet, path string) *ast.File {
	text, err := os.ReadFile(path)
	if err != nil {
		fail(err)
	}
	sourceText[path] = text
	file, err := parser.ParseFile(fset, path, text, parser.SkipObjectResolution|parser.ParseComments)
	if err != nil {
		fail(err)
	}
	return file
}

// load is the packages of the program `args`: the files of the package `main`, or a
// module, given by its folder or its `go.mod` (`project`).
func load(fset *token.FileSet, args []string) []*source {
	if len(args) == 1 {
		if info, err := os.Stat(args[0]); err == nil && (info.IsDir() || filepath.Base(args[0]) == "go.mod") {
			return project(fset, args[0])
		}
	}
	src := &source{path: "main"}
	for _, arg := range args {
		src.files = append(src.files, parseFile(fset, arg))
	}
	return []*source{src}
}

// project is the package `main` in the folder of the module `arg`, and the packages of
// the module that it imports, each after those it imports.
func project(fset *token.FileSet, arg string) []*source {
	root := arg
	if filepath.Base(arg) == "go.mod" {
		root = filepath.Dir(arg)
	}
	mod := modulePath(filepath.Join(root, "go.mod"))
	var srcs []*source
	seen := map[string]bool{}
	var add func(path, name string)
	add = func(path, name string) {
		if seen[path] {
			return
		}
		seen[path] = true
		dir := filepath.Join(root, name)
		pkg, err := build.ImportDir(dir, 0)
		if err != nil {
			fail(err)
		}
		src := &source{path: path, name: name}
		for _, f := range pkg.GoFiles {
			src.files = append(src.files, parseFile(fset, filepath.Join(dir, f)))
		}
		for _, imp := range pkg.Imports {
			if rest, ok := strings.CutPrefix(imp, mod+"/"); ok {
				add(imp, rest)
			}
		}
		srcs = append(srcs, src)
	}
	add(mod, "")
	return srcs
}

// modulePath is the path of the module of the file `go.mod`.
func modulePath(gomod string) string {
	text, err := os.ReadFile(gomod)
	if err != nil {
		fail(err)
	}
	for _, l := range strings.Split(string(text), "\n") {
		if rest, ok := strings.CutPrefix(strings.TrimSpace(l), "module "); ok {
			return strings.Trim(strings.TrimSpace(rest), `"`)
		}
	}
	fail(gomod + ": no line `module`")
	return ""
}
