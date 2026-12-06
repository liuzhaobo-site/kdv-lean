module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public section

namespace KdV

/-- Pick both radii before T, ρ and u. N represents the fixed ray norm. -/
theorem uniform_small_radii {K N ε : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ ρ U : ℝ, ρ < r → U < η →
      K*(ρ*N+U) < ε := by
  let d := ε / ((K+1)*(N+1))
  have hp : 0 < (K+1)*(N+1) := by positivity
  have hd : 0 < d := div_pos hε hp
  refine ⟨d/2, d/2, by positivity, by positivity, ?_⟩
  intro ρ U hρ hU
  have he : d*((K+1)*(N+1)) = ε := div_mul_cancel₀ ε hp.ne'
  have hρN := mul_le_mul_of_nonneg_right (le_of_lt hρ) hN
  have he₁ : ρ*N+U ≤ (d/2)*(N+1) := by linarith
  have he₂ := mul_le_mul_of_nonneg_left he₁ hK
  nlinarith [mul_nonneg hd.le hN, mul_nonneg hK (mul_nonneg hd.le hN), mul_nonneg hd.le hK]

theorem absorb_lipschitz {C e u q : ℝ} (he : 0 ≤ e) (hq : q ≤ 1/2)
    (h : e ≤ C*u+q*e) : e ≤ (2*C)*u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) he]

end KdV
