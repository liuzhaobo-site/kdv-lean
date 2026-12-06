module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace KdV.Spectrum

/-- Phase of the leftmost frequency after crossing the interval. -/
def angle (n : ℕ) : ℝ := -(n : ℝ) * (2 * Real.pi / 3)

theorem phase_data {n : ℕ} (h : n % 3 ≠ 0) :
    Real.cos (angle n) = -(1/2 : ℝ) ∧ Real.sin (angle n) ≠ 0 := by
  have hn : n % 3 + 3 * (n / 3) = n := Nat.mod_add_div n 3
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hcos : Real.cos (angle n) = -(1/2 : ℝ) := by
    unfold angle
    rcases hr with hr | hr
    · rw [hr] at hn
      have hn' : (1 : ℝ) + 3 * (n / 3 : ℕ) = n := by exact_mod_cast hn
      rw [show -(n : ℝ) * (2 * Real.pi / 3) =
          -(Real.pi - Real.pi / 3) - (n / 3 : ℕ) * (2 * Real.pi) by rw [← hn']; ring]
      rw [Real.cos_sub_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    · rw [hr] at hn
      have hn' : (2 : ℝ) + 3 * (n / 3 : ℕ) = n := by exact_mod_cast hn
      rw [show -(n : ℝ) * (2 * Real.pi / 3) =
          (Real.pi - Real.pi / 3) - (n / 3 + 1 : ℕ) * (2 * Real.pi) by
            push_cast; rw [← hn']; ring]
      rw [Real.cos_sub_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
  refine ⟨hcos, ?_⟩
  intro hs
  have h' := Real.sin_sq_add_cos_sq (angle n)
  rw [hs, hcos] at h'
  norm_num at h'

/-- Orient the real mode by choosing either phase zero or its reflected phase. -/
theorem oriented_phase {θ p : ℝ} (hc : Real.cos θ = -(1/2 : ℝ))
    (hs : Real.sin θ ≠ 0) (hp : p ≠ 0) :
    ∃ d : ℝ, 0 < Real.cos d ∧ Real.cos (θ+d) < 0 ∧
      0 < (Real.sin (θ+d) - Real.sin d) / p := by
  rcases lt_or_gt_of_ne (div_ne_zero hs hp) with h | h
  · refine ⟨Real.pi - θ, ?_, ?_, ?_⟩
    · rw [Real.cos_pi_sub, hc]; norm_num
    · rw [show θ + (Real.pi - θ) = Real.pi by ring, Real.cos_pi]; norm_num
    · rw [show θ + (Real.pi - θ) = Real.pi by ring, Real.sin_pi, Real.sin_pi_sub, zero_sub, neg_div]; exact neg_pos.mpr h
  · exact ⟨0, by simp, by simp [hc], by simpa using h⟩

end KdV.Spectrum
