# Audit of the formalization for manuscript v37

Review date: 2026-12-06. Reviewer: Codex. This is a source and mathematical
correspondence audit, not a claim of independent human peer review.

## Assessment

The project gives closed Lean proofs of the core obstruction in Theorem 1.1
and the fractional endpoint obstruction in Corollary 1.2, using the concrete
function spaces and weak KdV equation described below. No unproved analytic
interface remains as an input to the final theorem. No local mathematical
axiom, placeholder proof or vacuous parameter class was found.

The formal propositions were checked by Lean. Their correspondence with the
manuscript was reviewed separately; the kernel does not interpret LaTeX.
The assessment does not cover novelty claims, publication priority, every
background citation, or questions about negative Sobolev orders.

## Binding to v37

The reviewed manuscript has the title stated in the root README and source
SHA-256 `b2fa02c2bb02c859e635e061103275e10d760e3e26b3b7f1c9154d16b79b91f7`.
It is not distributed here.

The original proof project accompanied v35. Theorem 1.1, Corollary 1.2, the
KdV initial-boundary value problem, the critical length class, the operator
domain, the Lax equations, the nonlinear lift identity and the moment
derivative agree between v35 and v37 after whitespace normalization.

All 19 displayed formulas in the main proof were compared. Sixteen are
unchanged. One has different sentence punctuation. The remaining two
distinguish the initial loss constant C1 from the terminal estimate constant
C2. The final amplitude restriction uses C1, while the lower-bound constant
is 5/C2. The Lean estimates already distinguish these two roles.
The energy class, weak-solution reference, control norm, quantifier order,
initial direction and uniformity requirements are unchanged.

The source mapping in `source-map.json` contains manuscript labels, line
ranges, normalized block hashes and Lean declarations. It contains no
manuscript text.

## Definitions and possible hidden assumptions

| Object | Formal definition or bridge | Audit finding |
| --- | --- | --- |
| Critical lengths | `Critical`, `Spectrum.length` | Positive natural k and l, the specified mod-three condition, and the exact length formula. A concrete admissible length is proved separately. |
| Initial states and controls | `IntervalL2`, `SmoothInput` | Real L2 classes for Lebesgue measure restricted to open intervals; the direction is a nonzero compactly supported smooth test function. |
| Energy class | `NguyenSolution`, `HasIntervalWeakDeriv` | Continuous L2-valued trajectories with state and distributional spatial derivative in time-space L2. No higher regularity is assumed of the final controls or solutions. |
| Weak PDE | `AdjointTest`, `WeakIdentity` | The nonlinear KdV integral identity, correct initial and right Neumann terms, and the prescribed terminal and spatial conditions on tests. |
| Initial and Dirichlet traces | `nguyen_iff_energy` | The additional explicit traces in the internal energy representation are recovered from the natural weak identity. They do not restrict the final solution class. |
| Test class | `smoothTestSolution_iff_nguyen` | Globally smooth admissible tests and the closed-rectangle C3 convention define the same trajectories in the required range. |
| Uniformity | `ObstructionAt`, `paper_obstruction_nguyen` | The same direction and positive constants precede all time, amplitude and control quantifiers. Existence and the lower bound for every energy solution are conclusions. |
| Spatial operator | `operatorGraph_iff_sobolev`, `complexOperatorGraph_iff_sobolev` | The integral graph agrees with distributional H3 and the three specified boundary traces. |
| Fractional endpoints | `KdVPrincipalGraph`, `kdVPrincipalGraph_eq_balakrishnan_closure` | Concrete complex resolvent integrals, integer graph iterates, and a proved graph closure identification with the Balakrishnan realization. |
| Control Hs norm | `restrictionNorm`, `restrictionNorm_eq_real` | Infimum over finite-norm Fourier-weighted extensions; the nonempty-extension guard prevents use of an empty infimum as an admissible control. |

The weak identity was compared with Nguyen, arXiv:2302.06237v2,
Definition 3.1 and equation (3.14), setting both Dirichlet data to zero,
right Neumann data to u, and source to minus the state times its spatial
derivative. The signs and the complete test class match that specialization.
[External definition](https://arxiv.org/pdf/2302.06237v2#page=17).

The usual interpretation of the explicit Balakrishnan realization as the
principal sectorial power is a mathematical convention checked in this review.
The project does not additionally formalize the general equivalence with a
separately defined Dunford holomorphic functional calculus.

## Main proof correspondence

| v37 source lines | Mathematical step | Lean declarations/files | Classification |
| --- | --- | --- | --- |
| 225-244 | Critical mode and initial direction | `Spectrum.exists_critical_mode`, `modeSetup_of_critical` | Proved in Lean |
| 246-265 | Energy solutions, uniform estimates and smooth reduction | `linear_pde_input`, `UniformLinearNeumann.toSmallEnergyFlow`, `ray_cylinder_input` | Proved in Lean |
| 267-303 | Backward Lax lift and compatibility | `Lift.c1_terminal_data`, `Lift.spatial_lax_family`, `Lift.defect_vanishes`, `Lift.classical_lift_exists` | Proved in Lean |
| 300-303 | Nonlinear combination identity | `Lift.nonlinear_identity`, instantiated on the constructed lift | Algebra proved and connected to actual fields |
| 305-334 | Differentiation and boundary integration by parts | `Moment.paper_moment_derivative`, `Moment/Green.lean` | Proved in Lean |
| 336-367 | Simultaneous positivity and moment monotonicity | `Positivity.exists_common_scale`, `Positivity.affine_Q`, `Estimates.smooth_moment` | Proved in Lean |
| 369-394 | Initial quadratic form and lower bound | `Estimates.initial_spatial`, `Estimates.initial_linear_pairing` | Proved in Lean |
| 396-414 | Terminal estimate and final assembly | `Estimates.terminal_spatial`, `obstruction_of_flow_and_lift`, `obstruction_of_rayEstimates` | Proved in Lean |
| 263-265, 140-147 | Extension to all L2 controls | `smoothControls_dense`, `lowerBound_of_smooth`, `paper_obstruction_nguyen` | Proved in Lean |
| 159-188 | Fractional endpoint corollary | `kdVPrincipal_test`, `paper_principal_corollary`, `paper_common_radius` | Proved for the concrete endpoint model |

The intermediate interfaces `RayEstimates`, `SmallEnergyFlow`,
`SmoothRealization` and `RayCylinderInput` contain substantial analytic
properties. The final proof provides their witnesses: concrete linear
responses, nonlinear fixed points and uniqueness, classical persistence on a
fixed smooth ray, the actual Lax lift, moment estimates and endpoint continuity.
They are not assumptions left to the reader.

## Evidence and nonvacuity

The complete original project build covered 176 local modules. Axiom output
was checked for all 630 public theorems and 291 definitions. Only `propext`,
`Classical.choice` and `Quot.sound` occurred.

The dependency closure was extracted from Lean's actual types and values.
`paper_obstruction_nguyen` reaches 1909 local declarations in 155 modules;
`paper_principal_corollary` reaches 2001 in 159 modules. Counts include private
and generated declarations. No reachable local axiom or opaque declaration
was found. `dependency-summary.json` records these counts without distributing
the manuscript or private local paths.

`statement-audit.lean` adds four external checks without changing any original
proof: an expanded statement, an admissible length with k=1 and l=2, a legal
test with nonzero right Neumann trace, and a nonzero initial state and solution
at positive time and amplitude. These eliminate the relevant empty-length,
empty-time, empty-solution and suppressed-control-test mechanisms.

The original 177 Lean files are unchanged. Their hashes and the fixed
environment files are recorded in `source-integrity.json`. Release logs and
the full axiom inventory are included under `evidence/`. These are evidence of
actual runs, not substitutes for rerunning the checker.

Remaining compiler messages are nonfatal lint and deprecated-name warnings.
No mathematical repair or change of theorem was made during release assembly.
