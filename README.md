# KdV formalization accompanying manuscript v37

**Failure of small-time local null controllability for the KdV equation at
critical lengths with L2 Neumann controls**

Yuesheng Zhuo and Zhaobo Liu

This source package contains the Lean proof project, an English audit report,
the mapping to manuscript v37, and reproducible verification commands. It does
not contain the manuscript, its figures, or any PDF or LaTeX source.

## Verified mathematical scope

The main result is `KdV.paper_obstruction_nguyen` in
[`KdV/Paper/NguyenEndpoints.lean`](KdV/Paper/NguyenEndpoints.lean).
For every length in the manuscript's specified critical class, it proves the
existence of fixed positive time, amplitude and control thresholds, a positive
lower-bound constant, and a fixed nonzero smooth compactly supported direction.
For every admissible time, positive amplitude, and L2 Neumann control in the
fixed ball, an energy solution exists and every such solution satisfies the
quantitative terminal L2 lower bound.

The principal fractional endpoint corollary is
`KdV.paper_principal_corollary` in
[`KdV/Paper/PrincipalCorollary.lean`](KdV/Paper/PrincipalCorollary.lean).
`KdV.paper_common_radius` also records a common direction and control radius
across nonnegative orders.

The audit checked the definitions of the weak solution and its tests, the
concrete spatial operator, the fixed quantifiers, the actual proof dependencies,
and possible vacuous premises. See
[`verification/AUDIT_REPORT.md`](verification/AUDIT_REPORT.md).
Lean checks the formal propositions; correspondence with the manuscript is a
separate, documented semantic review.

## Reproduce

Install [elan](https://lean-lang.org/install/) and Python 3, with Git available.
From this directory, run:

```sh
./check.sh --fetch-cache
```

The project requests its pinned Lean toolchain automatically through elan.
The cache command uses the pinned Mathlib sources; it does not update the
dependency lockfile. Once dependencies are available, the offline entry point is:

```sh
./check.sh
```

The script builds all 176 project modules, audits every one of the 630 public
theorems and 291 definitions, checks required final types, and runs four
additional statement and nonvacuity tests. It accepts only `propext`,
`Classical.choice`, and `Quot.sound` as foundational axioms. Any failed check
returns a nonzero exit code. Each run saves full logs and JSON data under
`verification/results/`. This is not a tactic search or a repair script.

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for details and the tested scope.

## Fixed environment and provenance

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- All transitive revisions: [`lake-manifest.json`](lake-manifest.json).
- Reviewed v37 manuscript source SHA-256:
  `b2fa02c2bb02c859e635e061103275e10d760e3e26b3b7f1c9154d16b79b91f7`.
- Version comparison and source locations:
  [`verification/source-map.json`](verification/source-map.json).
- Original mathematical Lean files are byte-for-byte unchanged. Three historical
  comments still say v35; v37 has the same core theorem statements and proof
  formulas. The version correspondence was checked rather than inferred from
  those comments. The auxiliary audit file has separate provenance.

Release evidence is in [`verification/evidence/`](verification/evidence/).
Dependency sources and binary caches are deliberately excluded. No license
terms for third-party dependencies are replaced by this package.
