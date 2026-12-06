module
public import KdV.Control.ControlSourcePrefix

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory
namespace KdV
namespace LinearNeumannResponse
variable {L T : ℝ} {hL : 0 < L} {hT : 0 < T} (F : LinearNeumannResponse hL.le hT.le)

/-- Truncated Duhamel operator acting on L² time-space gradients. -/
def prefixBilinear (r : ℝ) : MixedL2 T L →L[ℝ] MixedL2 T L →L[ℝ] MixedL2 T L := by
  let A := (beforeTimeCLM (T := T) 2 (IntervalL2 L) r).comp ((energyGradient hL.le hT.le).comp (-F.source))
  exact (A.postcomp (MixedL2 T L)).comp (spaceTimeProductCLM hL.le T)

theorem prefixBilinear_bound (r : ℝ) : ‖F.prefixBilinear (hL := hL) (hT := hT) r‖ ≤ ‖F.source‖*Real.sqrt L := by
  apply (F.prefixBilinear (hL := hL) (hT := hT) r).opNorm_le_bound₂ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  intro g v
  let p := spaceTimeProductCLM hL.le T g v
  change ‖beforeTime r (energyGradient hL.le hT.le (-F.source p))‖ ≤ _
  calc
    _ ≤ ‖energyGradient hL.le hT.le (-F.source p)‖ := beforeTime_norm _ _
    _ ≤ ‖(-F.source p)‖ := le_max_right .. 
    _ = ‖F.source p‖ := norm_neg _
    _ ≤ ‖F.source‖*‖p‖ := F.source.le_opNorm p
    _ ≤ ‖F.source‖*(‖spaceTimeProductCLM hL.le T‖*‖g‖*‖v‖) :=
      mul_le_mul_of_nonneg_left ((spaceTimeProductCLM hL.le T).le_opNorm₂ g v) (norm_nonneg _)
    _ ≤ ‖F.source‖*(Real.sqrt L*‖g‖*‖v‖) := by gcongr; exact spaceTimeProductCLM_norm _ _
    _ = _ := by ring

theorem forced_mild_prefix_gradient (hc : Critical L) {r : ℝ} (hr : r ∈ Icc 0 T)
    {z : LinearInput L T} {Y : EnergyBanach hL.le hT.le}
    (hY : Y = F.linearInputCLM z + F.duhamel Y Y) :
    let G := energyGradient hL.le hT.le
    let U := beforeTime r (G Y)
    U = beforeTime r (G (F.linearInputCLM z)) + F.prefixBilinear (hL := hL) (hT := hT) r U U := by
  let G := energyGradient hL.le hT.le
  let U := G Y
  let P := spaceTimeProductCLM hL.le T
  have h := congrArg (fun a => beforeTime r (G a)) hY
  change beforeTime r U = beforeTime r (G (F.linearInputCLM z + F.duhamel Y Y)) at h
  rw [map_add,beforeTime_add,F.duhamel_apply] at h
  change beforeTime r U = beforeTime r (G (F.linearInputCLM z)) + beforeTime r (G (F.source (-(P U U)))) at h
  rw [F.causal_of_critical (hL := hL) (hT := hT) hc r hr,beforeTime_neg,beforeTime_product,map_neg] at h
  exact h

/-- Two forced small energy solutions with equal initial data, boundary
controls and volume forces on (0,r) agree through r. Both ports may differ
arbitrarily on (r,T). -/
theorem forced_prefix_unique (hc : Critical L) {r : ℝ} (hr : r ∈ Icc 0 T) {z w : LinearInput L T}
    {Y Z : EnergyBanach hL.le hT.le}
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2)
    (hY : Y = F.linearInputCLM z + F.duhamel Y Y) (hZ : Z = F.linearInputCLM w + F.duhamel Z Z)
    (bY : ‖Y‖ ≤ F.solutionRadius) (bZ : ‖Z‖ ≤ F.solutionRadius) :
    EqOn (flattenProfile hT.le Y.val.1) (flattenProfile hT.le Z.val.1) (Icc 0 r) ∧
    beforeTime r Y.val.2 = beforeTime r Z.val.2 := by
  let G := energyGradient hL.le hT.le
  let U := beforeTime r (G Y)
  let V := beforeTime r (G Z)
  have hU : ‖U‖ ≤ F.solutionRadius := (beforeTime_norm r (G Y)).trans ((le_max_right ..).trans bY)
  have hV : ‖V‖ ≤ F.solutionRadius := (beforeTime_norm r (G Z)).trans ((le_max_right ..).trans bZ)
  have e₁ := F.forced_mild_prefix_gradient (hL := hL) (hT := hT) hc hr hY
  have e₂ := F.forced_mild_prefix_gradient (hL := hL) (hT := hT) hc hr hZ
  have same := F.linearInput_prefix_gradient (hL := hL) (hT := hT) hc hr hi hu hq
  change U = _ + F.prefixBilinear (hL := hL) (hT := hT) r U U at e₁
  change V = _ + F.prefixBilinear (hL := hL) (hT := hT) r V V at e₂
  rw [same] at e₁
  have hsmall : ‖F.prefixBilinear (hL := hL) (hT := hT) r‖*(‖U‖+‖V‖) ≤ 1/2 := by
    have hB := (mul_le_mul_of_nonneg_right (F.prefixBilinear_bound (hL := hL) (hT := hT) r) F.solutionRadius_pos.le).trans F.radius_contracts
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hU hV) (norm_nonneg (F.prefixBilinear (hL := hL) (hT := hT) r))]
  have e := stable_quadratic_solution (F.prefixBilinear (hL := hL) (hT := hT) r) e₁ e₂ hsmall
  have hgrad : U = V := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [sub_self,norm_zero,mul_zero] using e))
  refine ⟨?_,hgrad⟩
  rcases hr.1.eq_or_lt with hzero|hpos
  · subst r
    simpa only [Icc_self,eqOn_singleton] using
      ((F.forced_mild_iff z Y).mp hY).1.trans (hi.trans ((F.forced_mild_iff w Z).mp hZ).1.symm)
  have hr' : Ioo (0:ℝ) r ⊆ Ioo 0 T := Ioo_subset_Ioo_right hr.2
  have hTg : (fun t => Y.val.2 t) =ᵐ[intervalMeasure r] (fun t => Z.val.2 t) := by
    have eu : ⇑U =ᵐ[intervalMeasure r] (Ioo 0 r).indicator (⇑(G Y)) :=
      ae_restrict_of_ae_restrict_of_subset hr' (beforeTime_ae r (G Y))
    have ev : ⇑V =ᵐ[intervalMeasure r] (Ioo 0 r).indicator (⇑(G Z)) :=
      ae_restrict_of_ae_restrict_of_subset hr' (beforeTime_ae r (G Z))
    rw [hgrad] at eu
    filter_upwards [eu.symm.trans ev,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
    change (G Y) t = (G Z) t
    simpa only [indicator_of_mem hmem] using ht
  have ha : flattenProfile hT.le Y.val.1 =ᵐ[intervalMeasure r] flattenProfile hT.le Z.val.1 := by
    filter_upwards [hTg, ae_restrict_of_ae_restrict_of_subset hr' ((energyPair_iff hL.le hT.le Y.val).mp Y.property),
      ae_restrict_of_ae_restrict_of_subset hr' ((energyPair_iff hL.le hT.le Z.val).mp Z.property)] with t he hy hz
    exact ((dirichletSlice_iff hL.le _ _).mp hy).1.trans
      ((congrArg (primitiveCLM hL.le) he).trans ((dirichletSlice_iff hL.le _ _).mp hz).1.symm)
  apply Measure.eqOn_Icc_of_ae_eq volume hpos.ne
  · simpa only [intervalMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc] using ha
  · exact (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  · exact (Z.val.1.continuous.comp continuous_projIcc).continuousOn

/-- Equality on the prefix for the canonical solutions with the same two
input ports on (0,r), assuming both data lie in the forced existence ball. -/
theorem forcedTrajectory_prefix_eq (hc : Critical L) {r : ℝ} (hr : r ∈ Icc 0 T) {z w : LinearInput L T}
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2)
    (hz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) (hw : ‖F.linearInputCLM w‖ ≤ F.solutionRadius/2) :
    EqOn (flattenProfile hT.le (F.forcedTrajectory z).val.1) (flattenProfile hT.le (F.forcedTrajectory w).val.1)
       (Icc 0 r) ∧ beforeTime r (F.forcedTrajectory z).val.2 = beforeTime r (F.forcedTrajectory w).val.2 :=
  F.forced_prefix_unique (hL := hL) (hT := hT) hc hr hi hu hq (F.forcedTrajectory_spec hz).2
    (F.forcedTrajectory_spec hw).2 (F.forcedTrajectory_spec hz).1 (F.forcedTrajectory_spec hw).1

end LinearNeumannResponse
end KdV
