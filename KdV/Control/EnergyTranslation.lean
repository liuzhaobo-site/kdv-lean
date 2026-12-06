module
public import KdV.Control.SecondEnergyJet
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

theorem interval_translate_measure (a T : ℝ) :
    MeasurePreserving (fun s : ℝ => a+s) (intervalMeasure T) (volume.restrict (Ioo a (a+T))) := by
  have he : Ioo 0 T = (fun s : ℝ => a+s) ⁻¹' Ioo a (a+T) := by
    ext s
    simp only [mem_Ioo,mem_preimage]
    constructor <;> rintro ⟨hs,ht⟩ <;> constructor <;> linarith
  rw [intervalMeasure,he]
  exact (measurePreserving_add_left volume a).restrict_preimage_emb (measurableEmbedding_addLeft a) _

theorem interval_translate_ae {a T S : ℝ} (ha : 0 ≤ a) (haT : a+T ≤ S) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂intervalMeasure S, p s) : ∀ᵐ s ∂intervalMeasure T, p (a+s) :=
  (interval_translate_measure a T).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha haT) h)

theorem interval_translate_memLp {E : Type*} [NormedAddCommGroup E] {a T S : ℝ}
    (ha : 0 ≤ a) (haT : a+T ≤ S) {p : ENNReal} {f : ℝ → E} (hf : MemLp f p (intervalMeasure S)) :
    MemLp (fun s => f (a+s)) p (intervalMeasure T) :=
  (hf.mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha haT))).comp_measurePreserving
    (interval_translate_measure a T)

def translatedEnergyPair {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (ha : 0 ≤ a) (haT : a+T ≤ S)
    (U : EnergyBanach hL hS) : EnergyPair L T :=
  (⟨fun t => energyCurve U (a+t), (energyCurve_continuous U).comp (continuous_const.add continuous_subtype_val)⟩,
    (interval_translate_memLp ha haT (Lp.memLp U.val.2)).toLp)

def translatedEnergy {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hT : 0 ≤ T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (U : EnergyBanach hL hS) : EnergyBanach hL hT := by
  refine ⟨translatedEnergyPair ha haT U,(energyPair_iff ..).mpr ?_⟩
  filter_upwards [interval_translate_ae ha haT ((energyPair_iff ..).mp U.property),
    (interval_translate_memLp ha haT (Lp.memLp U.val.2)).coeFn_toLp,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hg hs
  change DirichletSlice L (energyCurve U (a+(projIcc 0 T hT t : ℝ))) _ 
  rw [projIcc_of_mem hT (Ioo_subset_Icc_self hs)]
  exact hg ▸ ht

theorem translatedEnergy_curve {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (haT : a+T ≤ S) (U : EnergyBanach hL hS) (t : ℝ) (ht : t ∈ Icc 0 T) :
    energyCurve (translatedEnergy hT ha haT U) t = energyCurve U (a+t) := by
  change energyCurve U (a + (projIcc 0 T hT t : ℝ)) = _
  rw [projIcc_of_mem hT ht]

theorem translatedEnergy_gradient {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (haT : a+T ≤ S) (U : EnergyBanach hL hS) :
    ⇑(translatedEnergy hT ha haT U).val.2 =ᵐ[intervalMeasure T] (fun t => U.val.2 (a+t)) :=
  (interval_translate_memLp ha haT (Lp.memLp U.val.2)).coeFn_toLp

end KdV
