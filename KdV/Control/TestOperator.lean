module

public import KdV.Control.Spaces
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section

open Set

namespace KdV

noncomputable def testDerivative {L : ℝ} (g : SmoothInput L) : SmoothInput L :=
  ⟨deriv g, (contDiff_infty_iff_deriv.mp g.contDiff).2, g.hasCompactSupport.deriv,
    tsupport_deriv_subset.trans g.tsupport_subset⟩

/-- Restriction of the differential expression ∂ + ∂³ to real test functions. -/
noncomputable def testKdV {L : ℝ} (g : SmoothInput L) : SmoothInput L :=
  testDerivative g + testDerivative (testDerivative (testDerivative g))

theorem testKdV_apply {L : ℝ} (g : SmoothInput L) (x : ℝ) :
    testKdV g x = deriv g x + deriv (deriv (deriv g)) x := rfl

/-- Every integer iterate obeys all three homogeneous operator boundary conditions. -/
theorem test_iterate_boundary {L : ℝ} (g : SmoothInput L) (n : ℕ) :
    let v := testKdV^[n] g
    v 0 = 0 ∧ v L = 0 ∧ deriv v L = 0 := by
  let v := testKdV^[n] g
  have left : (0 : ℝ) ∉ tsupport v := fun h => (lt_irrefl 0) (v.tsupport_subset h).1
  have right : L ∉ tsupport v := fun h => (lt_irrefl L) (v.tsupport_subset h).2
  exact ⟨image_eq_zero_of_notMem_tsupport left,
    image_eq_zero_of_notMem_tsupport right, deriv_of_notMem_tsupport right⟩

end KdV
