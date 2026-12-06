module
public import KdV.Control.EnergyTranslation
public import KdV.Control.DelayWeak

@[expose] public section
noncomputable section
namespace KdV
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

private theorem localized_kernel_integral {L S T a : ℝ} (hL : 0 < L) (hS : 0 < S)
    (ha : 0 ≤ a) (haT : a+T ≤ S) {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S))
    {x₀ : IntervalL2 L} {u : IntervalL2 S} {q : KdVForcing L S}
    (H : ForcedWeak L S (x₀,u) q y) (U : IntervalL2 T) (Q : KdVForcing L T)
    (eu : ⇑U =ᵐ[intervalMeasure T] (fun t => u (a+t)))
    (eq : ⇑Q =ᵐ[intervalMeasure T] (fun t => q (a+t)))
    {χ : SmoothInput L} (W : AdjointKernel χ) (φ : SmoothInput T) :
    (∫ t, W.load (φ t) (deriv φ t) (U t,y (a+t),Q t) ∂intervalMeasure T) = 0 := by
  let b := fun s : ℝ => φ (s-a)
  have cb : ContDiff ℝ ∞ b := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have db (s : ℝ) : deriv b s = deriv φ (s-a) := by
    simpa only [b,sub_eq_add_neg] using deriv_comp_add_const (⇑φ) (-a) s
  have outside (s : ℝ) (hs : s ∉ Ioo a (a+T)) : b s = 0 ∧ deriv b s = 0 := by
    have hn : s-a ∉ tsupport φ := fun h => hs (by
      obtain ⟨p,q'⟩ := φ.tsupport_subset h; exact ⟨by linarith,by linarith⟩)
    exact ⟨(show φ (s-a) = 0 from image_eq_zero_of_notMem_tsupport hn),
      (db s).trans (deriv_of_notMem_tsupport hn)⟩
  let K := fun s => W.load (b s) (deriv b s) (u s,y s,q s)
  have hK := W.forced_integral hL hS cb (outside S (fun h => (not_lt_of_ge haT) h.2)).1 cy
    (Or.inr (outside 0 (fun h => (not_lt_of_ge ha) h.1)).1) H
  have hμ : (intervalMeasure S).restrict (Ioo a (a+T)) = volume.restrict (Ioo a (a+T)) := by
    rw [intervalMeasure,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo ha haT)]
  calc
    _ = ∫ t, K (a+t) ∂intervalMeasure T := by
      apply integral_congr_ae
      filter_upwards [eu,eq] with t ut qt
      simp only [K,db,b,add_sub_cancel_left,ut,qt]
    _ = ∫ s, K s ∂volume.restrict (Ioo a (a+T)) :=
      (interval_translate_measure a T).integral_comp (measurableEmbedding_addLeft a) K
    _ = ∫ s, K s ∂intervalMeasure S := by
      rw [← hμ,← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      by_cases h : s ∈ Ioo a (a+T)
      · exact indicator_of_mem h _
      · obtain ⟨h1,h2⟩ := outside s h
        simp [indicator_of_notMem h,K,AdjointKernel.load,h1,h2]
    _ = 0 := hK

/-- Arbitrary interior time cuts preserve the full weak equation. The initial
datum of the cut is the actual value of the parent trajectory at the cut time. -/
theorem forcedWeak_restrict_translate {L S T a : ℝ} (hc : Critical L) (hL : 0 < L)
    (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (F : LinearNeumannResponse hL.le hT.le) {x₀ : IntervalL2 L} {u : IntervalL2 S}
    {q : KdVForcing L S} {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S))
    (H : ForcedWeak L S (x₀,u) q y) (U : IntervalL2 T) (Q : KdVForcing L T)
    (eu : ⇑U =ᵐ[intervalMeasure T] (fun t => u (a+t)))
    (eq : ⇑Q =ᵐ[intervalMeasure T] (fun t => q (a+t))) :
    ForcedWeak L T (y a,U) Q (fun t => y (a+t)) := by
  let Y := F.data (y a,U)+F.source Q
  let z := energyCurve Y
  let v := fun t => y (a+t)
  have H' := (F.represents (y a,U) Q Y).mp rfl
  have cz : ContinuousOn z (Icc 0 T) := (energyCurve_continuous _).continuousOn
  have cv : ContinuousOn v (Icc 0 T) :=
    cy.comp (continuousOn_const.add continuousOn_id) (fun _ ht => ⟨add_nonneg ha ht.1,(add_le_add_right ht.2 _).trans haT⟩)
  have Z : ZeroKernelTests L T (fun t => z t-v t) := by
    intro χ W φ
    have j1 := W.forced_integral hL hT φ.contDiff (test_iterate_boundary φ 0).2.1 cz
      (Or.inr (test_iterate_boundary φ 0).1) H'.2
    have j2 := localized_kernel_integral hL hS ha haT cy H U Q eu eq W φ
    have i1 := W.load_integrable φ.contDiff cz U Q
    have i2 := W.load_integrable φ.contDiff cv U Q
    calc
      _ = ∫ t,W.load (φ t) (deriv φ t) (U t,z t,Q t) -
          W.load (φ t) (deriv φ t) (U t,v t,Q t) ∂intervalMeasure T := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        dsimp only
        rw [W.probe]
        simp only [AdjointKernel.load,inner_sub_right]
        ring
      _ = 0 := by rw [integral_sub i1 i2,j1,j2,sub_self]
  have Z0 : (fun t => z t-v t) 0 = 0 := by
    change z 0-y (a+0)=0
    rw [add_zero,show z 0 = y a from H'.1,sub_self]
  have e := Z.zero_trajectory hc hT (cz.sub cv) Z0
  apply H'.2.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact sub_eq_zero.mp (e (Ioo_subset_Icc_self ht))

end KdV
