module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open MeasureTheory intervalIntegral Set

namespace KdV.Estimates

/-- Taylor's integral remainder at the left endpoint, for the actual spatial functions. -/
theorem taylor_left {f f₁ f₂ : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t ∈ Icc 0 L, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc 0 L, HasDerivAt f₁ (f₂ t) t)
    (hc : ContinuousOn f₂ (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x-(f 0+x*f₁ 0) = ∫ t in 0..x, (x-t)*f₂ t := by
  have hs : uIcc 0 x ⊆ Icc 0 L := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have hk : ContinuousOn (fun t => (x-t)*f₂ t) (uIcc 0 x) :=
    (continuousOn_const.sub continuousOn_id).mul (hc.mono hs)
  have h := integral_eq_sub_of_hasDerivAt (f := fun t => (x-t)*f₁ t+f t)
    (a := 0) (b := x) (f' := fun t => (x-t)*f₂ t) (fun t ht => by
      have hsub : HasDerivAt (fun t : ℝ => x-t) (-1) t := by
        exact (hasDerivAt_id' t).const_sub x
      convert (hsub.mul (hf₁ t (hs ht))).add (hf t (hs ht)) using 1; ring)
    hk.intervalIntegrable
  simpa [add_comm] using h.symm

/-- A pointwise bound uniform in x, by the spatial L¹ norm of f''. -/
theorem taylor_left_bound {f f₁ f₂ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc 0 L, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc 0 L, HasDerivAt f₁ (f₂ t) t)
    (hc : ContinuousOn f₂ (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |f x-(f 0+x*f₁ 0)| ≤ L * ∫ t in 0..L, |f₂ t| := by
  have hs : uIcc 0 x ⊆ Icc 0 L := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have hk : ContinuousOn (fun t => (x-t)*f₂ t) (uIcc 0 x) :=
    (continuousOn_const.sub continuousOn_id).mul (hc.mono hs)
  have hw : ContinuousOn (fun t => L*|f₂ t|) (uIcc 0 x) :=
    continuousOn_const.mul (hc.mono hs).abs
  rw [taylor_left hf hf₁ hc hx]
  calc
    _ ≤ ∫ t in 0..x, |(x-t)*f₂ t| := abs_integral_le_integral_abs hx.1
    _ ≤ ∫ t in 0..x, L*|f₂ t| := by
      apply integral_mono_on hx.1 hk.abs.intervalIntegrable hw.intervalIntegrable
      intro t ht
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_right (by linarith [ht.1,hx.2]) (abs_nonneg _)
    _ = L * ∫ t in 0..x, |f₂ t| := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply integral_mono_interval le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => abs_nonneg _))
      exact (show ContinuousOn (fun t => |f₂ t|) (uIcc 0 L) by simpa [uIcc_of_le hL] using hc.abs).intervalIntegrable

end KdV.Estimates
