module
public import KdV.Control.WeakRestriction

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

theorem translated_energy_product {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (haT : a+T ≤ S) (Y Z : EnergyBanach hL hS) :
    ⇑(energyProductCLM hL hT (translatedEnergy hT ha haT Y) (translatedEnergy hT ha haT Z))
      =ᵐ[intervalMeasure T] (fun t => energyProductCLM hL hS Y Z (a+t)) := by
  let y := translatedEnergy hT ha haT Y
  let z := translatedEnergy hT ha haT Z
  have h1 := (spatialProductCLM hL).coeFn_holder (r := 1) y.val.2 z.val.2
  have h2 := (spatialProductCLM hL).coeFn_holder (r := 1) Y.val.2 Z.val.2
  filter_upwards [h1,interval_translate_ae ha haT h2,translatedEnergy_gradient hT ha haT Y,
    translatedEnergy_gradient hT ha haT Z] with t e1 e2 e3 e4
  change energyProductCLM hL hT y z t = spatialProductCLM hL (y.val.2 t) (z.val.2 t) at e1
  change energyProductCLM hL hS Y Z (a+t) = spatialProductCLM hL (Y.val.2 (a+t)) (Z.val.2 (a+t)) at e2
  change y.val.2 t = _ at e3
  change z.val.2 t = _ at e4
  change energyProductCLM hL hT y z t = energyProductCLM hL hS Y Z (a+t)
  rw [e1,e2,e3,e4]

/-- Recover the actual nonlinear weak equation on a subinterval on which
the mother body source is zero. The imposed Neumann trace may be nonzero. -/
theorem nonlinearWeak_restrict_translate {L S T a : ℝ} (hc : Critical L) (hL : 0 < L)
    (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (F : LinearNeumannResponse hL.le hT.le) (Y : EnergyBanach hL.le hS.le)
    {x₀ : IntervalL2 L} {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (x₀,u) (q-energyProductCLM hL.le hS.le Y Y) (energyCurve Y))
    (U : IntervalL2 T) (eu : ⇑U =ᵐ[intervalMeasure T] fun t => u (a+t))
    (eq : ∀ᵐ t ∂intervalMeasure T, q (a+t) = 0) :
    let Z := translatedEnergy hT.le ha haT Y
    WeakIdentity L T (energyCurve Y a) U (energyCurve Z) Z.val.2 := by
  let Z := translatedEnergy hT.le ha haT Y
  let old := energyProductCLM hL.le hS.le Y Y
  let new := energyProductCLM hL.le hT.le Z Z
  have er : ⇑(-new) =ᵐ[intervalMeasure T] fun t => (q-old) (a+t) := by
    filter_upwards [Lp.coeFn_neg new,interval_translate_ae ha haT (Lp.coeFn_sub q old),
      eq,translated_energy_product hT.le ha haT Y Y] with t en es ef ep
    change (-new) t = -(new t) at en
    change (q-old) (a+t) = q (a+t) - old (a+t) at es
    change new t = old (a+t) at ep
    rw [en,es,ef,ep,zero_sub]
  apply (forcedWeak_neg_product hL.le hT.le (energyCurve Y a,U) Z).mp
  have H := forcedWeak_restrict_translate hc hL hS hT ha haT F (energyCurve_continuous Y).continuousOn hw U (-new) eu er
  apply H.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact (translatedEnergy_curve hT.le ha haT Y t (Ioo_subset_Icc_self ht)).symm

end KdV
