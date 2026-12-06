module
public import KdV.Control.EnergyTranslation
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter
open scoped Topology

private theorem untranslate_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} (c : ℝ) (v : E) (d : HasDerivAt (fun s => u (c+s)) v 0) : HasDerivAt u v c := by
  have e : HasDerivAt (fun s => u (c+s)) v (c-c) := sub_self c ▸ d
  simpa [add_sub_cancel,Function.comp_def] using e.comp_sub_const c c

private theorem eval_translated_curve {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E →L[ℝ] V) (F : ℝ → E) (u : ℝ → V) (c : ℝ) (hf : ContDiffAt ℝ 2 F 0)
    (he : (⇑e ∘ F) =ᶠ[𝓝 0] (fun h => u (c+h))) :
    HasDerivAt u (e (deriv F 0)) c ∧ HasDerivAt (deriv u) (e (deriv (deriv F) 0)) c := by
  have d0 : HasDerivAt (⇑e ∘ F) (e (deriv F 0)) 0 :=
    e.hasFDerivAt.comp_hasDerivAt 0 (hf.differentiableAt (by norm_num)).hasDerivAt
  have eD := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have d1 : HasDerivAt (⇑e ∘ deriv F) (e (deriv (deriv F) 0)) 0 := e.hasFDerivAt.comp_hasDerivAt 0 eD
  have eqd : (⇑e ∘ deriv F) =ᶠ[𝓝 0] (fun h => deriv u (c+h)) := by
    filter_upwards [he.deriv,hf.eventually (by norm_num)] with h hh hF
    have D : HasDerivAt (⇑e ∘ F) (e (deriv F h)) h :=
      e.hasFDerivAt.comp_hasDerivAt h (hF.differentiableAt (by norm_num)).hasDerivAt
    exact D.deriv.symm.trans (hh.trans (deriv_comp_const_add u c h))
  exact ⟨untranslate_derivative c _ (d0.congr_of_eventuallyEq he.symm),
    untranslate_derivative c _ (d1.congr_of_eventuallyEq eqd.symm)⟩

theorem parameter_translation_derivatives {L S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S}
    (F : ℝ → EnergyBanach hL hS) (hf : ContDiffAt ℝ 2 F 0) (c : ℝ)
    (he : (fun h => energyCurve (F h) c) =ᶠ[𝓝 0] (fun h => energyCurve (F 0) (c+h))) :
    HasDerivAt (energyCurve (F 0)) (energyCurve (deriv F 0) c) c ∧
    HasDerivAt (deriv (energyCurve (F 0))) (energyCurve (deriv (deriv F) 0) c) c := by
  let e := evalEnergy hL hS (projIcc 0 S hS c)
  have ev (Z : EnergyBanach hL hS) : e Z = energyCurve Z c := rfl
  have he' : (⇑e ∘ F) =ᶠ[𝓝 0] (fun h => energyCurve (F 0) (c+h)) := by
    simpa only [Function.comp_def,ev] using he
  simpa only [ev] using eval_translated_curve e F (energyCurve (F 0)) c hf he'
/-- Observation at an interior start time converts two derivatives of the
translation parameter in the fixed energy Banach space into two actual L²
time derivatives of the restricted trajectory. -/
def translatedSecondJet {L S a T : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (F : ℝ → EnergyBanach hL hS) (hf : ContDiffAt ℝ 2 F 0)
    (he : ∀ t ∈ Icc 0 T, (fun h => energyCurve (F h) (a+t)) =ᶠ[𝓝 0]
      (fun h => energyCurve (F 0) (a+t+h)))
    (p₀ r₀ : IntervalL2 L) (hy : DirichletSlice L (energyCurve (F 0) a) p₀)
    (hv : DirichletSlice L (energyCurve (deriv F 0) a) r₀) : SecondEnergyJet hL hT := by
  let restrict := translatedEnergy (hL := hL) (hS := hS) hT ha haT
  have e (Z : EnergyBanach hL hS) (t) (ht : t ∈ Icc 0 T) :
      energyCurve (restrict Z) t = energyCurve Z (a+t) := translatedEnergy_curve hT ha haT Z t ht
  have h (t) (ht : t ∈ Icc 0 T) := parameter_translation_derivatives F hf (a+t) (he t ht)
  refine {
    y := restrict (F 0), v := restrict (deriv F 0), a := restrict (deriv (deriv F) 0)
    p₀ := p₀, r₀ := r₀, initial := ?_, initialVel := ?_, time := ?_, timeVel := ?_ }
  · simpa only [e (F 0) 0 (left_mem_Icc.mpr hT),add_zero] using hy
  · simpa only [e (deriv F 0) 0 (left_mem_Icc.mpr hT),add_zero] using hv
  · intro t ht
    rw [e _ t ht]
    exact (((h t ht).1.comp_const_add a t).hasDerivWithinAt).congr_of_mem (e (F 0)) ht
  · intro t ht
    rw [e _ t ht]
    apply (((h t ht).2.comp_const_add a t).hasDerivWithinAt).congr_of_mem _ ht
    exact fun s hs => (e _ s hs).trans (h s hs).1.deriv.symm

theorem translatedEnergy_initial {L a T S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (haT : a+T ≤ S) (U : EnergyBanach hL hS) :
    energyCurve (translatedEnergy hT ha haT U) 0 = energyCurve U a := by
  simpa only [add_zero] using translatedEnergy_curve hT ha haT U 0 (left_mem_Icc.mpr hT)

theorem translated_initial_velocity {L S : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S}
    (F : ℝ → EnergyBanach hL hS) (hf : ContDiffAt ℝ 2 F 0) (a : ℝ)
    (he : (fun h => energyCurve (F h) a) =ᶠ[𝓝 0] (fun h => energyCurve (F 0) (a+h)))
    (P : ℝ → IntervalL2 L) (v : IntervalL2 L) (dP : HasDerivWithinAt P v (Iic a) a)
    (hist : energyCurve (F 0) =ᶠ[𝓝[Iic a] a] P) :
    energyCurve (F 0) a = P a ∧ energyCurve (deriv F 0) a = v := by
  have d : HasDerivWithinAt P (energyCurve (deriv F 0) a) (Iic a) a :=
    (parameter_translation_derivatives F hf a he).1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      hist.symm (le_rfl : a ≤ a)
  exact ⟨hist.eq_of_nhdsWithin (le_rfl : a ≤ a),
    (d.derivWithin (uniqueDiffWithinAt_Iic a)).symm.trans (dP.derivWithin (uniqueDiffWithinAt_Iic a))⟩

end KdV
