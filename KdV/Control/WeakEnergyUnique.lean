module

public import KdV.Control.LinearWeakUniqueness
public import KdV.Control.DenseLinearResponse

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

theorem DirichletSlice.gradient_unique {L : ℝ} (hL : 0 < L) {y p q : IntervalL2 L}
    (hp : DirichletSlice L y p) (hq : DirichletSlice L y q) : p = q := by
  have weak {v : IntervalL2 L} (hv : DirichletSlice L y v) : HasIntervalWeakDeriv L y v := by
    apply (weakDeriv_iff_primitive hL (Lp.memLp y) (Lp.memLp v)).mpr
    refine ⟨0,?_⟩
    filter_upwards [hv.1] with x hx
    change y x = 0 + ∫ s in 0..x, v s
    rwa [zero_add]
  exact Lp.ext (HasIntervalWeakDeriv.unique (Lp.memLp p) (Lp.memLp q) (weak hp) (weak hq))

theorem energy_eq_of_profile_eq {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {Y Z : EnergyBanach hL.le hT} (h : Y.val.1 = Z.val.1) : Y = Z := by
  apply Subtype.ext
  refine Prod.ext h ?_
  apply Lp.ext
  filter_upwards [(energyPair_iff hL.le hT Y.val).mp Y.property,
    (energyPair_iff hL.le hT Z.val).mp Z.property] with t hy hz
  rw [h] at hy
  exact hy.gradient_unique hL hz

/-- Equal data and sources cancel in the exact double-integral weak equation. -/
theorem forcedWeak_energy_sub {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (d : LinearInput L T) {Y Z : EnergyBanach hL.le hT.le}
    (hY : ForcedWeak L T d.1 d.2 (flattenProfile hT.le Y.val.1))
    (hZ : ForcedWeak L T d.1 d.2 (flattenProfile hT.le Z.val.1)) :
    ForcedWeak L T 0 0 (flattenProfile hT.le (Y-Z).val.1) := by
  intro φ hφ
  obtain ⟨U,hU⟩ := testResidual_eq_clm hL hT hφ (adjoint_third_spatial_cont hL hT hφ)
  have e1 : testResidual hL.le hT.le φ (d,Y) = 0 := hY φ hφ
  have e2 : testResidual hL.le hT.le φ (d,Z) = 0 := hZ φ hφ
  have eq : ((d,Y) - (d,Z)) = ((0 : LinearInput L T),Y-Z) := by simp
  change testResidual hL.le hT.le φ (0,Y-Z) = 0
  rw [← hU,← eq,map_sub,hU,hU,e1,e2,sub_self]

/-- Fixed-data weak uniqueness at precisely the input type used by
responseOfEnergySolver, including the L² space-time gradient. -/
theorem forcedWeak_energy_unique {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (d : LinearInput L T) (Y Z : EnergyBanach hL.le hT.le)
    (hY0 : flattenProfile hT.le Y.val.1 0 = d.1.1)
    (hY : ForcedWeak L T d.1 d.2 (flattenProfile hT.le Y.val.1))
    (hZ0 : flattenProfile hT.le Z.val.1 0 = d.1.1)
    (hZ : ForcedWeak L T d.1 d.2 (flattenProfile hT.le Z.val.1)) : Y = Z := by
  let y := flattenProfile hT.le (Y-Z).val.1
  have hy : ContinuousOn y (Icc 0 T) := ((Y-Z).val.1.continuous.comp continuous_projIcc).continuousOn
  have h0 : y 0 = 0 := by
    change flattenProfile hT.le Y.val.1 0-flattenProfile hT.le Z.val.1 0 = 0
    rw [hY0,hZ0,sub_self]
  have H := forcedWeak_zero_unique hc hT hy h0 (forcedWeak_energy_sub hL hT d hY hZ)
  apply energy_eq_of_profile_eq hL hT.le
  apply ContinuousMap.ext
  intro t
  have e := H t.property
  change (Y.val.1 (projIcc 0 T hT.le (t:ℝ)) - Z.val.1 (projIcc 0 T hT.le (t:ℝ))) = 0 at e
  rw [projIcc_of_mem hT.le t.property] at e
  exact sub_eq_zero.mp e

def responseOfCriticalEnergySolver {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le)
    (hw : ∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
      ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1)) :
    LinearNeumannResponse hL.le hT.le :=
  responseOfEnergySolver hL.le hT.le F hw (forcedWeak_energy_unique hc hL hT)

end KdV
