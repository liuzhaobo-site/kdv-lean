module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

def form (k l : ℕ) := k ^ 2 + k * l + l ^ 2

def length (k l : ℕ) : ℝ := 2 * Real.pi * Real.sqrt ((form k l : ℝ) / 3)

/-- The residue condition can be recovered from the quadratic form. -/
theorem form_mod_three (k l : ℕ) :
    form k l % 3 = (2 * k + l) ^ 2 % 3 := by
  have h : (2 * k + l)^2 = form k l + 3 * (k ^ 2 + k * l) := by unfold form; ring
  rw [h, Nat.add_mul_mod_self_left]

theorem admissible_iff (k l : ℕ) : (2 * k + l) % 3 ≠ 0 ↔ form k l % 3 ≠ 0 := by
  rw [form_mod_three, pow_two, Nat.mul_mod]
  have h := Nat.mod_lt (2 * k + l) (by decide : 0 < 3)
  interval_cases e : ((2 * k + l) % 3) <;> decide

theorem length_pos {k l : ℕ} (hk : 0 < k) : 0 < length k l := by
  unfold length form
  positivity

theorem form_eq_of_length_eq {k l i j : ℕ} (h : length k l = length i j) :
    form k l = form i j := by
  unfold length at h
  have h' := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h
  have he := congrArg (· ^ 2) h'
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at he
  exact_mod_cast (show (form k l : ℝ) = form i j by linarith)

theorem representation_independent {k l i j : ℕ} (h : length k l = length i j) :
    (2 * k + l) % 3 ≠ 0 ↔ (2 * i + j) % 3 ≠ 0 := by
  rw [admissible_iff, admissible_iff, form_eq_of_length_eq h]

theorem length_ne_integer_period {k l : ℕ} (hc : (2 * k + l) % 3 ≠ 0) (n : ℕ) :
    length k l ≠ 2 * Real.pi * n := by
  intro h
  unfold length at h
  have h' := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h
  have he := congrArg (· ^ 2) h'
  rw [Real.sq_sqrt (by positivity)] at he
  have hn : form k l = 3 * n ^ 2 := by
    exact_mod_cast (show (form k l : ℝ) = 3 * (n : ℝ)^2 by linarith)
  exact (admissible_iff k l).mp hc (by rw [hn, Nat.mul_mod_right])

end KdV.Spectrum
