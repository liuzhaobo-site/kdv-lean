# Reproducing the v37 verification

## Requirements

Use elan to select the exact toolchain in `lean-toolchain`. Python 3, Git and
a POSIX shell are needed. Internet access is needed only when the pinned
toolchain, dependency checkouts or Mathlib compiled cache are absent. Adequate
disk space is needed for those dependencies, which are much larger than this
source archive.

No `lake update` is part of the workflow. Preserve `lake-manifest.json`.

## Commands

```sh
./check.sh --fetch-cache
```

This discovers the project's direct Mathlib imports, then runs
`lake exe cache get` with those Mathlib module names as separate arguments,
followed by the full verification. It does not request cache entries for local
KdV modules, which are compiled from source. The cache is
an optimization, not a proof assumption. If the official cache service is
unavailable, the exact source dependencies can instead be compiled with
`./check.sh`, which may take substantially longer.

With dependencies already present:

```sh
./check.sh
```

The equivalent audit command is:

```sh
python3 verification/verify.py --require-paper
```

Each run creates a timestamped directory in `verification/results/`. Its
numbered command logs include stdout, stderr and exit codes. `audit.json`
records the fixed environment, module hashes, declarations, axiom dependencies
and the expected manuscript digest. No manuscript file is required for the
build. If you have the v37 source separately, compare its SHA-256 to the value
in `verification/manuscript.json` to check that it is the reviewed version.

The integrity manifest detects changes to the reviewed mathematical sources,
the three fixed environment files and the separate statement audit source.
It is a reproducibility check, not a digital signature. It intentionally fails
after editing those files; a modified development project needs a new review.

## What is actually checked

1. Source integrity and a scan for local proof escapes.
2. Import coverage of every project module through `KdV.lean`.
3. Full `lake build` using the fixed manifest.
4. Complete final theorem types and `#print axioms` for all public theorems
   and public definitions found in the project source inventory.
5. An independently expanded natural weak-solution statement.
6. A concrete admissible critical length, a nonzero initial state and solution,
   and a legitimate test whose right Neumann trace is nonzero.

Only `propext`, `Classical.choice` and `Quot.sound` are accepted as foundational
axioms. A failed compilation, missing declaration, missing axiom output,
unexpected axiom or integrity mismatch fails the run.

Optional direct kernel replay with the pinned Lean distribution is available:

```sh
lake env leanchecker -v KdV.Paper.NguyenEndpoints
lake env leanchecker -v KdV.Paper.PrincipalCorollary
```

## Release testing

The release was built and audited locally using the exact pinned toolchain
and dependency checkouts. A new extraction of the delivered ZIP was then
tested with an empty project build directory and matching pre-existing
dependency caches. The result and command output are recorded alongside the
archive and in its evidence directory. This establishes a fresh project
source build; it is not a test of a new online toolchain installation on every
operating system.

Semantic review is not automated by these commands. The human-readable audit
report records the mapping to the paper. The general equivalence of all
definitions of sectorial fractional powers is not a theorem added by this
project; the concrete positive-axis resolvent and Balakrishnan graph used here
are the implementation of the paper's endpoint convention.
