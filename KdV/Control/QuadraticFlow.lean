module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace KdV

open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference estimate for the quadratic Duhamel map, with neither symmetry
nor a sign condition imposed on the bilinear solution operator B. -/
theorem quadratic_difference (B : E →L[ℝ] E →L[ℝ] E) (x y : E) :
    ‖B x x - B y y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have h : B x x - B y y = B x (x-y) + B (x-y) y := by
    simp [map_sub]
  rw [h]
  calc
    _ ≤ ‖B x (x-y)‖ + ‖B (x-y) y‖ := norm_add_le _ _
    _ ≤ ‖B‖*‖x‖*‖x-y‖ + ‖B‖*‖x-y‖*‖y‖ :=
      add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ = _ := by ring

/-- Small-data contraction in any complete energy space, given the linear and
bilinear solution operators. The permissible linear data have norm at most R/2. -/
theorem exists_quadratic_solution [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E)
    (d : E) {R : ℝ} (hR : 0 ≤ R) (hd : ‖d‖ ≤ R / 2) (hB : ‖B‖ * R ≤ 1/4) :
    ∃ y : E, ‖y‖ ≤ R ∧ d + B y y = y := by
  let S := closedBall (0 : E) R
  let F := fun y => d + B y y
  have hm : MapsTo F S S := by
    intro y hy
    have hy' : ‖y‖ ≤ R := by simpa [S, mem_closedBall, dist_zero_right] using hy
    change dist (d + B y y) 0 ≤ R
    rw [dist_zero_right]
    have H := B.le_of_opNorm₂_le_of_le le_rfl hy' hy'
    linarith [norm_add_le d (B y y), mul_le_mul_of_nonneg_right hB hR]
  have hcontract : ContractingWith (1/2) (hm.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (d + B (x:E) x) (d + B (y:E) y) ≤ ((1/2 : NNReal) : ℝ)*dist (x:E) y
    rw [dist_add_left, dist_eq_norm, dist_eq_norm]
    have hx : ‖(x:E)‖ ≤ R := by simpa only [dist_zero_right] using (show dist (x:E) 0 ≤ R from x.property)
    have hy : ‖(y:E)‖ ≤ R := by simpa only [dist_zero_right] using (show dist (y:E) 0 ≤ R from y.property)
    refine (quadratic_difference B x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg B)]
  obtain ⟨y, hy, hf, _⟩ := ContractingWith.exists_fixedPoint'
    (s := S) isClosed_closedBall.isComplete hm hcontract (x := 0) (by simpa [S] using hR)
    (edist_ne_top _ _)
  exact ⟨y, by simpa [S, mem_closedBall] using hy, hf⟩

theorem stable_quadratic_solution (B : E →L[ℝ] E →L[ℝ] E) {x y d e : E}
    (hx : x = d + B x x) (hy : y = e + B y y)
    (hs : ‖B‖ * (‖x‖ + ‖y‖) ≤ 1/2) : ‖x-y‖ ≤ 2 * ‖d-e‖ := by
  have he : x-y = (d-e) + (B x x-B y y) := by
    calc
      x-y = (d + B x x) - (e + B y y) := congrArg₂ (· - ·) hx hy
      _ = _ := by abel
  have h := norm_add_le (d-e) (B x x-B y y)
  rw [← he] at h
  linarith [quadratic_difference B x y, mul_le_mul_of_nonneg_right hs (norm_nonneg (x-y))]

end KdV
