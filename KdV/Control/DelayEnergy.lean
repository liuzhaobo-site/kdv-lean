module

public import KdV.Control.TimeDelay

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

def delayedProfile {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) : OnSegment S (IntervalL2 L) :=
  ⟨fun t => rightShift h (flattenProfile hS Y.val.1) t,
    continuousOn_iff_continuous_domRestrict.mp (rightShift_continuousOn hS hh
      (Y.val.1.continuous.comp continuous_projIcc).continuousOn hin)⟩

theorem flatten_delayedProfile {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 S) :
    flattenProfile hS (delayedProfile hh Y hin) t = rightShift h (flattenProfile hS Y.val.1) t := by
  simp only [flattenProfile,delayedProfile,projIcc_of_mem hS ht]; rfl

def rightShiftEnergy {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) : EnergyBanach hL hS := by
  refine ⟨(delayedProfile hh Y hin,rightShiftLp hh Y.val.2),(energyPair_iff hL hS _).mpr ?_⟩
  filter_upwards [rightShiftLp_ae hh Y.val.2,ae_restrict_mem (μ := volume) measurableSet_Ioo,
    rightShift_ae_transfer hh ((energyPair_iff hL hS Y.val).mp Y.property)] with t hg hti ht
  rw [flatten_delayedProfile hh Y hin (Ioo_subset_Icc_self hti),hg]
  by_cases h : h<t
  · simpa [rightShift,h] using ht h
  · simpa [rightShift,h] using (dirichletSlice_iff hL 0 0).mpr (by simp)

theorem rightShiftEnergy_norm_le {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) : ‖rightShiftEnergy hh Y hin‖ ≤ ‖Y‖ := by
  apply max_le _ ((rightShiftLp_norm_le hh Y.val.2).trans (le_max_right ..))
  apply (ContinuousMap.norm_le _ (norm_nonneg Y.val.1)).mpr _ |>.trans (le_max_left ..)
  intro t
  change ‖rightShift h (flattenProfile hS Y.val.1) t‖ ≤ ‖Y.val.1‖
  by_cases ht : h<(t:ℝ)
  · simpa [rightShift,ht,flattenProfile] using Y.val.1.norm_coe_le_norm (projIcc 0 S hS ((t:ℝ)-h))
  · simp [rightShift,ht]

theorem rightShift_energyProduct {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) :
    let Z := rightShiftEnergy hh Y hin
    energyProductCLM hL hS Z Z = rightShiftLp hh (energyProductCLM hL hS Y Y) := by
  let Z := rightShiftEnergy hh Y hin
  let B := energyProductCLM hL hS
  have eval (U : EnergyBanach hL hS) :
      ∀ᵐ t ∂intervalMeasure S, B U U t = primitiveProduct hL (U.val.2 t) (U.val.2 t) :=
    (spatialProductCLM hL).coeFn_holder (r := 1) U.val.2 U.val.2
  have g : ⇑Z.val.2 =ᵐ[intervalMeasure S] rightShift h Y.val.2 := rightShiftLp_ae hh Y.val.2
  apply Lp.ext
  filter_upwards [eval Z,rightShift_ae_transfer hh (eval Y),rightShiftLp_ae hh (B Y Y),g] with t hz hy hs hg
  change B Z Z t = rightShiftLp hh (B Y Y) t
  rw [hz,hs,hg]
  by_cases ht : h<t
  · simpa [rightShift,ht] using (hy ht).symm
  · have hzero : primitiveProduct hL 0 0 = 0 := by change spatialProductCLM hL 0 0 = 0; simp
    simp [rightShift,ht,hzero]

end KdV
