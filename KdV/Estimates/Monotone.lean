module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

public section

namespace KdV.Estimates

theorem moment_derivative_nonneg {L E B R K Y J' : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hR : -(K*Y*E) ≤ R) (hsmall : K*Y ≤ 3/L) (hJ : J' = (3/L)*E+B+R) :
    0 ≤ J' := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hE]

theorem moment_endpoint {T : ℝ} (hT : 0 ≤ T) {J D : ℝ → ℝ}
    (hc : ContinuousOn J (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt J (D t) t)
    (hp : ∀ t ∈ Set.Ioo 0 T, 0 ≤ D t) : J 0 ≤ J T := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc (f' := D)
  · simpa only [interior_Icc] using
      (fun t ht => (hd t ht).hasDerivWithinAt (s := Set.Ioo 0 T))
  · simpa only [interior_Icc] using hp
  · exact ⟨le_rfl, hT⟩
  · exact ⟨hT, le_rfl⟩
  · exact hT

end KdV.Estimates
