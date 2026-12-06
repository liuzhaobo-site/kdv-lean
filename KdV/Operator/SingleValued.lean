module

public import KdV.Operator.RealInverse
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set intervalIntegral Filter

/-- If the primitive is zero a.e., the Lebesgue derivative is zero a.e. -/
private theorem zero_derivative {L : ℝ} (hL : 0 < L) {F g : ℝ → ℝ}
    (hI : IntervalIntegrable g volume 0 L) (hcont : ContinuousOn F (Icc 0 L))
    (h : ∀ t ∈ Icc 0 L, F t - F 0 = ∫ s in 0..t, g s) (hz : F =ᵐ[intervalMeasure L] 0) :
    g =ᵐ[intervalMeasure L] 0 := by
  have he : EqOn F 0 (Ioo 0 L) := Measure.eqOn_Ioo_of_ae_eq volume hz (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hI.ae_hasDerivAt_integral] with t ht hi
  have ht' := ht (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hi) 0 (by simp)
  have he' : (fun _ : ℝ => -F 0) =ᶠ[nhds t] (fun b => ∫ s in 0..b, g s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with u hu
    have h1 := he hu
    change F u = 0 at h1
    rw [← h u (Ioo_subset_Icc_self hu),h1,zero_sub]
  exact (ht'.congr_of_eventuallyEq he').unique (hasDerivAt_const t (-F 0))

/-- Single-valuedness of the differential operator at zero. -/
theorem operatorGraph_zero_input {L : ℝ} (hL : 0 < L) {f : IntervalL2 L}
    (hf : OperatorGraph L 0 f) : f = 0 := by
  obtain ⟨v,p,q,d,hd,hx,hf,_,_,_,H⟩ := hf
  have hdI : IntegrableOn d (Icc 0 L) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := d) (μ := volume)).mpr (hd.integrable (by norm_num))
  have hq := operator_primitive_cont hL.le hdI (fun t ht => (H t ht).2.2)
  have hp := operator_primitive_cont hL.le (hq.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).2.1)
  have hv := operator_primitive_cont hL.le (hp.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).1)
  have hi (g : ℝ → ℝ) (hc : ContinuousOn g (Icc 0 L)) : IntervalIntegrable g volume 0 L :=
    (by simpa [uIcc_of_le hL.le] using hc : ContinuousOn g (uIcc 0 L)).intervalIntegrable
  have hzv := hx.symm.trans (Lp.coeFn_zero ..)
  have hzp := zero_derivative hL (hi p hp) hv (fun t ht => (H t ht).1) hzv
  have hzq := zero_derivative hL (hi q hq) hp (fun t ht => (H t ht).2.1) hzp
  have hzd := zero_derivative hL ((show IntegrableOn d (uIcc 0 L) by simpa [uIcc_of_le hL.le] using hdI).intervalIntegrable)
    hq (fun t ht => (H t ht).2.2) hzq
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
  filter_upwards [hf,hzp,hzd] with t ht h1 h2
  simp [ht,h1,h2]

theorem operatorGraph_singleValued {L : ℝ} (hL : 0 < L) {x f g : IntervalL2 L}
    (hf : OperatorGraph L x f) (hg : OperatorGraph L x g) : f = g := by
  have he : OperatorGraph L 0 (f-g) := by simpa [sub_eq_add_neg] using operatorGraph_combine hL hf hg 1 (-1)
  exact sub_eq_zero.mp (operatorGraph_zero_input hL he)

end KdV
