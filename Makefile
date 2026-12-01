# The tools that are missing from the PATH.
MISSING := $(strip $(foreach t,lake dune clang,$(if $(shell command -v $(t)),,$(t))))

ifneq ($(MAKECMDGOALS),init)
ifneq ($(MISSING),)
$(error missing: $(MISSING). Run `make init` first: it opens a shell with the needed deps: Lean, OCaml, dune and clang)
endif
endif

.PHONY: all test init

all:
	lake build
	frontend/ocaml/build.sh

test: all
	lake build DivaTest
	test/cli.sh

NIX = nix --extra-experimental-features "nix-command flakes"

# `lake env true` downloads Lean and the Lean libraries of `lake-manifest.json`.
init:
	$(NIX) develop --command lake env true
	$(NIX) develop
