module

public import KdV.Control.TestOperator
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

namespace KdV

noncomputable def testMul {L : ℝ} (f g : SmoothInput L) : SmoothInput L :=
  ⟨(⇑f) * (⇑g), f.contDiff.mul g.contDiff, f.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans f.tsupport_subset⟩

/-- The recursively computed KdV compatibility data at t=0.
Leibniz' rule for ∂ₜⁿ(y yₓ) gives the binomial coefficient. -/
noncomputable def initialJet {L : ℝ} (ψ : SmoothInput L) (n : ℕ) : SmoothInput L :=
  match n with
  | 0 => ψ
  | n+1 => -testKdV (initialJet ψ n) -
      ∑ j : Fin (n+1), (n.choose j : ℝ) •
        testMul (initialJet ψ j) (testDerivative (initialJet ψ (n-j)))
termination_by n
decreasing_by all_goals omega

theorem compact_data_compatible {L T : ℝ} (ψ : SmoothInput L) (u : SmoothInput T) (n : ℕ) :
    initialJet ψ n 0 = 0 ∧ initialJet ψ n L = 0 ∧
    deriv (initialJet ψ n) L = (testDerivative^[n] u) 0 := by
  obtain ⟨h₀, hL, hx⟩ := test_iterate_boundary (initialJet ψ n) 0
  obtain ⟨hu, _, _⟩ := test_iterate_boundary (testDerivative^[n] u) 0
  exact ⟨h₀, hL, hx.trans hu.symm⟩

end KdV
