module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace KdV.Lift

open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint continuity of a pointwise time derivative on a compact spatial
set gives a true derivative in the uniform norm. -/
theorem profile_hasDerivAt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F G : ℝ → C(X,E)) (t : ℝ)
    (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hF : ∀ s x, HasDerivAt (fun v => F v x) (G s x) s) : HasDerivAt F (G t) t := by
  have hc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hG
  have heq : F = fun s => F t + ∫ v in t..s, G v := by
    funext s
    ext x
    let ev := ContinuousMap.evalCLM ℝ x (M := E)
    change F s x = F t x + ev (∫ v in t..s, G v)
    rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable t s)]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v x)
      ((ev.continuous.comp hc).intervalIntegrable t s)
    change (∫ v in t..s, ev (G v)) = F s x - F t x at h
    rw [h]
    abel
  rw [heq]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (F t)

abbrev Profile (L : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0:ℝ) L,E)

noncomputable def extendProfile {L : ℝ} (hL : 0 ≤ L) (f : Profile L E) (x : ℝ) : E :=
  f (projIcc 0 L hL x)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extendProfile_continuous {L : ℝ} (hL : 0 ≤ L) (f : Profile L E) :
    Continuous (extendProfile hL f) := f.continuous.comp continuous_projIcc

noncomputable def primitiveProfile {L : ℝ} (hL : 0 ≤ L) (f : Profile L E) : Profile L E :=
  ⟨fun x => ∫ s in 0..(x:ℝ), extendProfile hL f s,
    (intervalIntegral.differentiable_integral_of_continuous (a := 0)
      (extendProfile_continuous hL f)).continuous.comp continuous_subtype_val⟩

/-- Primitive on continuous profiles over the closed segment, as a bounded
linear map for the uniform norm. -/
noncomputable def primitiveCLM {L : ℝ} (hL : 0 ≤ L) :
    Profile L E →L[ℝ] Profile L E := by
  let P : Profile L E →ₗ[ℝ] Profile L E := {
    toFun := primitiveProfile hL
    map_add' := by
      intro f g
      ext x
      exact intervalIntegral.integral_add ((extendProfile_continuous hL f).intervalIntegrable _ _)
        ((extendProfile_continuous hL g).intervalIntegrable _ _)
    map_smul' := by
      intro c f
      ext x
      exact intervalIntegral.integral_smul c _ }
  refine P.mkContinuous L ?_
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg f))).mpr
  intro x
  change ‖∫ s in 0..(x:ℝ), extendProfile hL f s‖ ≤ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (x:ℝ))
    (fun s _ => f.norm_coe_le_norm (projIcc 0 L hL s))
  simpa [extendProfile,abs_of_nonneg x.2.1,mul_comm] using
    h.trans (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg x.2.1] using x.2.2 :
      |(x:ℝ)-0| ≤ L) (norm_nonneg f))

theorem primitive_zeroval {L : ℝ} (hL : 0 ≤ L) (f : Profile L E) :
    primitiveCLM hL f ⟨0,le_rfl,hL⟩ = 0 := by
  change (∫ s in (0:ℝ)..0, extendProfile hL f s) = _
  simp

theorem primitive_derivative_within {L x : ℝ} (hL : 0 ≤ L) (f : Profile L E)
    (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (extendProfile hL (primitiveCLM hL f))
      (extendProfile hL f x) (Icc 0 L) x := by
  have hc := extendProfile_continuous hL f
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply hd.hasDerivWithinAt.congr_of_mem _ hx
  intro s hs
  unfold extendProfile
  rw [projIcc_of_mem hL hs]
  rfl

end KdV.Lift
