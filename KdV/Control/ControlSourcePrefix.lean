module
public import KdV.Control.KernelResidual
public import KdV.Control.ForcedParameter
public import KdV.Control.SourceCausality

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory
namespace KdV

theorem beforeTimeCLM_smul {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (1 ≤ p)] (r c : ℝ) (q : Lp E p (intervalMeasure T)) :
    beforeTime r (c • q) = c • beforeTime r q := by
  apply Lp.ext
  filter_upwards [beforeTime_ae r (c • q), beforeTime_ae r q, Lp.coeFn_smul c q,
    Lp.coeFn_smul c (beforeTime r q)] with t h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.smul_apply,h₂]
  by_cases ht : t ∈ Ioo 0 r
  · simpa only [indicator_of_mem ht,Pi.smul_apply] using h₃
  · simp [ht]

def beforeTimeCLM {T : ℝ} (p : ENNReal) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (1 ≤ p)] (r : ℝ) : Lp E p (intervalMeasure T) →L[ℝ] Lp E p (intervalMeasure T) :=
  (show Lp E p (intervalMeasure T) →ₗ[ℝ] Lp E p (intervalMeasure T) from
    { toFun := beforeTime r, map_add' := beforeTime_add r, map_smul' := beforeTimeCLM_smul r }).mkContinuous
    1 (fun q => (one_mul ‖q‖).symm ▸ beforeTime_norm r q)

theorem all_ports_zero_prefix {L T r : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (hr : r ∈ Icc 0 T) {z : LinearInput L T} {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 = 0) (hi : z.1.1 = 0)
    (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] 0) (hq : ⇑z.2 =ᵐ[intervalMeasure r] 0)
    (hw : ForcedWeak L T z.1 z.2 y) : EqOn y 0 (Icc 0 r) := by
  rcases hr.1.eq_or_lt with he|hp
  · subst r; simpa only [Icc_self,eqOn_singleton,Pi.zero_apply] using h0
  apply ZeroKernelTests.zero_trajectory (hc := hc) (hT := hp) (hy := hy.mono (Icc_subset_Icc_right hr.2)) (h0 := h0)
  intro χ W a
  have outside (s : ℝ) (hs : s ∉ Ioo 0 r) : a s = 0 ∧ deriv a s = 0 := by
    have h : s ∉ tsupport a := fun hm => hs (a.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h⟩
  let B := fun s => W.load (a s) (deriv a s) (z.1.2 s,y s,z.2 s)
  have B0 (s : ℝ) (hs : s ∉ Ioo 0 r) : B s = 0 := by simp [B,AdjointKernel.load,(outside s hs).1,(outside s hs).2]
  have B0T (s : ℝ) (hs : s ∉ Ioo 0 T) : B s = 0 := B0 s (fun hm => hs (Ioo_subset_Ioo_right hr.2 hm))
  have hJ := W.forced_integral hL hT a.contDiff (outside T (fun hm => (not_lt_of_ge hr.2) hm.2)).1
    hy (Or.inl hi) hw
  calc
    _ = ∫ s, B s ∂intervalMeasure r := by
      apply integral_congr_ae
      filter_upwards [hu,hq] with s hs hq'
      rw [W.probe]
      simp only [B,AdjointKernel.load,hs,hq',Pi.zero_apply,zero_mul,inner_zero_right,mul_zero,zero_add,add_zero]
    _ = ∫ s, B s ∂intervalMeasure T := by
      change (∫ s in Ioo 0 r, B s) = ∫ s in Ioo 0 T, B s
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero B0,setIntegral_eq_integral_of_forall_compl_eq_zero B0T]
    _ = _ := hJ

theorem LinearNeumannResponse.linearInput_prefix_gradient {L T r : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) (hc : Critical L) (hr : r ∈ Icc 0 T) {z w : LinearInput L T}
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2) :
    beforeTime r (energyGradient hL.le hT.le (F.linearInputCLM z)) =
    beforeTime r (energyGradient hL.le hT.le (F.linearInputCLM w)) := by
  let G := energyGradient hL.le hT.le
  let W := F.linearInputCLM (z-w)
  have H := (F.represents (z-w).1 (z-w).2 W).mp (F.linearInputCLM_apply _)
  have h0 : (z-w).1.1 = 0 := sub_eq_zero.mpr hi
  have hu' : ⇑(z-w).1.2 =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub z.1.2 w.1.2),hu] with s hs he
    change (z.1.2-w.1.2) s = 0
    simpa only [Pi.sub_apply,he,sub_self,Pi.zero_apply] using hs
  have hq' : ⇑(z-w).2 =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub z.2 w.2),hq] with s hs he
    change (z.2-w.2) s = 0
    simpa only [Pi.sub_apply,he,sub_self,Pi.zero_apply] using hs
  have he := all_ports_zero_prefix hc hL hT hr (z := z-w) (y := flattenProfile hT.le W.val.1)
    (W.val.1.continuous.comp continuous_projIcc).continuousOn (H.1.trans h0) h0 hu' hq' H.2
  have ht : beforeTime r (G W) = 0 := by
    apply Lp.ext
    filter_upwards [beforeTime_ae r (G W),Lp.coeFn_zero (IntervalL2 L) 2 (intervalMeasure T),
      (energyPair_iff hL.le hT.le W.val).mp W.property] with s hp hz hd
    rw [hp,hz]
    by_cases hs : s ∈ Ioo 0 r
    · rw [indicator_of_mem hs]
      have hval : flattenProfile hT.le W.val.1 s = 0 := he (Ioo_subset_Icc_self hs)
      rw [hval] at hd
      exact hd.gradient_unique hL ((dirichletSlice_iff hL.le 0 0).mpr (by simp))
    · exact indicator_of_notMem hs _
  let P := beforeTimeCLM (T := T) 2 (IntervalL2 L) r
  change P (G (F.linearInputCLM (z-w))) = 0 at ht
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at ht
  exact ht

end KdV
