module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

namespace KdV.Spectrum
open MeasureTheory Set
open scoped ContDiff

/-- A continuous weight of nonzero mean admits an exactly normalized smooth,
compactly supported real direction inside the *open* spatial interval. -/
theorem normalized_direction {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : Continuous v) (hm : (∫ x in 0..L, v x) ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧
      (∫ x in 0..L, ψ x * v x) = 1 ∧ ψ ≠ 0 := by
  have htest : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 L ∧
      (∫ x in 0..L, g x * v x) ≠ 0 := by
    by_contra! h
    have H := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hv.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ioo 0 L)) (by
        intro g hg hcg hsg
        have hx := h g hg hcg hsg
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hx
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx' => by
          rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx' (hsg hmem)), zero_mul])] at hx
        exact hx)
    apply hm
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    apply integral_eq_zero_of_ae
    exact (ae_restrict_iff' measurableSet_Ioo).mpr H
  obtain ⟨g, hg, hcg, hsg, hI⟩ := htest
  let I := ∫ x in 0..L, g x * v x
  let ψ : ℝ → ℝ := fun x => I⁻¹ * g x
  have hnorm : (∫ x in 0..L, ψ x * v x) = 1 := by
    simp only [ψ, mul_assoc]
    exact (intervalIntegral.integral_const_mul _ _).trans (inv_mul_cancel₀ hI)
  refine ⟨ψ, contDiff_const.mul hg, (hcg.mul_left (f := fun _ => I⁻¹)), ?_, hnorm, ?_⟩
  · exact tsupport_mul_subset_right.trans hsg
  · intro he
    rw [he] at hnorm
    simp at hnorm

end KdV.Spectrum
