module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace KdV.Positivity

/-- The quadratic form uses the middle coefficient convention (2Bxy). -/
def boundaryForm (A B C x y : ℝ) : ℝ := A*x^2 + 2*B*x*y + C*y^2

theorem boundaryForm_pos {A B C x y : ℝ} (hA : 0 < A) (hdet : B^2 < A*C)
    (hv : x ≠ 0 ∨ y ≠ 0) : 0 < boundaryForm A B C x y := by
  have hid : A * boundaryForm A B C x y =
      (A*x+B*y)^2 + (A*C-B^2)*y^2 := by unfold boundaryForm; ring
  rcases eq_or_ne y 0 with rfl | hy
  · simp [boundaryForm, mul_pos hA (sq_pos_of_ne_zero (hv.resolve_right (by simp)))]
  · exact pos_of_mul_pos_right (hid ▸ add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hy))) hA.le

/-- One scale works for the left and right boundary forms and the affine slope. -/
theorem exists_common_scale {L p q m : ℝ} (hL : 0 < L)
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    ∃ s : ℝ, 0 < s ∧
      (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
        0 < boundaryForm (2/3) (1/L) (s*p-2/3) x y) ∧
      (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
        0 < boundaryForm (1/3) (-1/L) (s*q-1/3) x y) ∧
      L^3/36 < s*m := by
  let K := 2 + 3*(1/L)^2 + L^3/36
  let s := max (K/p) (max (K/q) (K/m))
  have hK : 0 < K := by dsimp [K]; positivity
  have h1 : K ≤ s*p := (div_le_iff₀ hp).mp (le_max_left _ _)
  have h2 : K ≤ s*q := (div_le_iff₀ hq).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : K ≤ s*m := (div_le_iff₀ hm).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨s, pos_of_mul_pos_left (hK.trans_le h1) hp.le, ?_, ?_, ?_⟩
  · intro x y hv
    apply boundaryForm_pos (by norm_num) _ hv
    dsimp [K] at h1
    nlinarith [sq_nonneg (1/L), pow_pos hL 3]
  · intro x y hv
    apply boundaryForm_pos (by norm_num) _ hv
    dsimp [K] at h2
    rw [neg_div, neg_sq]
    nlinarith [sq_nonneg (1/L), pow_pos hL 3]
  · dsimp [K] at h3
    nlinarith [sq_nonneg (1/L)]

/-- Positive leading coefficient and determinant persist on a closed short interval. -/
theorem boundary_short_time {A B C : ℝ → ℝ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) (hC : ContinuousAt C 0)
    (h0 : 0 < A 0) (hd : (B 0)^2 < A 0*C 0) :
    ∃ T > 0, ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      0 < boundaryForm (A t) (B t) (C t) x y := by
  have h : ∀ᶠ t in nhds (0:ℝ), 0 < A t ∧ (B t)^2 < A t*C t :=
    (hA.eventually (lt_mem_nhds h0)).and
      ((hB.pow 2).eventually_lt (hA.mul hC) hd)
  rcases Metric.eventually_nhds_iff.mp h with ⟨r, hr, hall⟩
  refine ⟨r/2, by positivity, ?_⟩
  intro t ht x y hv
  have ht' : dist t 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  exact boundaryForm_pos (hall ht').1 (hall ht').2 hv

end KdV.Positivity
