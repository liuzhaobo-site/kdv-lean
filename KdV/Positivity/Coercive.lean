module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

open Set intervalIntegral

namespace KdV.Positivity

theorem affine_norm_bound {L : ℝ} (hL : 0 ≤ L) (a b : ℝ) :
    (∫ x in 0..L, (a+b*x)^2) ≤ 2*L*a^2+2*L^3*b^2 := by
  calc
    _ ≤ ∫ _ in (0:ℝ)..L, 2*a^2+2*b^2*L^2 := by
      apply integral_mono_on hL (Continuous.intervalIntegrable (by fun_prop) 0 L)
        intervalIntegrable_const
      intro x hx
      have hxx : x^2 ≤ L^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hL hx.1)]
      nlinarith [sq_nonneg (a-b*x), mul_le_mul_of_nonneg_left hxx (sq_nonneg b)]
    _ = _ := by rw [integral_const]; simp; ring

/-- The norm on the right and the single coercivity constant are uniform over all affine h. -/
theorem affine_norm_coercive {L m : ℝ} (hL : 0 < L) (hm : L^3/36 < m) :
    ∃ c > 0, ∀ a b : ℝ, c * (∫ x in 0..L, (a+b*x)^2) ≤
      L/6*a^2+(m-L^3/36)*b^2 := by
  let c := min (1/12 : ℝ) ((m-L^3/36)/(2*L^3))
  have hc : 0 < c := lt_min (by norm_num) (div_pos (sub_pos.mpr hm) (by positivity))
  have h1 : c ≤ 1/12 := min_le_left _ _
  have h2 : c*(2*L^3) ≤ m-L^3/36 :=
    (le_div_iff₀ (by positivity : 0 < 2*L^3)).mp (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  intro a b
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*L*a^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
  nlinarith only [mul_le_mul_of_nonneg_left (affine_norm_bound hL.le a b) hc.le,h3,h4]

end KdV.Positivity
