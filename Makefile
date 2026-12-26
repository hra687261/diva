# The tools that are missing from the PATH.
MISSING := $(strip $(foreach t,lake dune clang cargo go,$(if $(shell command -v $(t)),,$(t))))

ifneq ($(MAKECMDGOALS),init)
ifneq ($(MISSING),)
$(error missing: $(MISSING). Run `make init` first: it opens a shell with the needed deps: Lean, OCaml, dune, clang, Rust and Go)
endif
endif

.PHONY: all test test-update init

all:
	lake build --wfail
	frontend/ocaml/build.sh
	frontend/rust/build.sh
	frontend/go/build.sh

JOBS = $(patsubst -j%,-j %,$(filter-out -j,$(filter -j%,$(MAKEFLAGS))))

# `make test STATS=1` prints the CPU time and the heartbeats of the tests.
# `make test STATS=FILE` also writes them to `FILE`, one line per test.
STATSARG = $(if $(STATS),--stats$(if $(filter-out 1,$(STATS)),=$(STATS)))

test: all
	lake build --wfail DivaTest
	test/cli.sh $(JOBS) $(UPDATE) $(STATSARG)

test-update: UPDATE = --update
test-update: test

NIX = nix --extra-experimental-features "nix-command flakes"

# `lake env true` downloads Lean and the Lean libraries of `lake-manifest.json`.
init:
	$(NIX) develop --command lake env true
	$(NIX) develop
