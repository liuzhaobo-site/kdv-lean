module
public import KdV.Operator.ComplexResolvent
public import KdV.Operator.ComplexSobolev

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- A point of the positive resolvent axis, obtained directly from the complex
boundary graph. At zero take its bounded Green inverse. -/
def kdVAxisResolvent {L : ℝ} (hc : Critical L) (t : ℝ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  if ht : 0 < t then (complex_right_half_plane hc (z := (t:ℂ)) ht).choose
  else (complex_green_inverse hc).choose

theorem kdVAxisResolvent_positive {L t : ℝ} (hc : Critical L) (ht : 0 < t) :
    ‖kdVAxisResolvent hc t‖ ≤ 1/t ∧ ∀ b x,
      ComplexOperatorGraph L x (b-t • x) ↔ x = kdVAxisResolvent hc t b := by
  rw [kdVAxisResolvent,dite_eq_left ht]
  have H := (complex_right_half_plane hc (z := (t:ℂ)) ht).choose_spec
  exact ⟨H.1,fun b x => H.2 b x⟩

theorem kdVAxisResolvent_zero {L : ℝ} (hc : Critical L) (x f : IntervalCL2 L) :
    ComplexOperatorGraph L x f ↔ x = kdVAxisResolvent hc 0 f := by
  simpa only [kdVAxisResolvent,dite_eq_right (lt_irrefl (0:ℝ))] using (complex_green_inverse hc).choose_spec x f

theorem ShiftFamily.axis_eq {L : ℝ} (R : ShiftFamily L) (hc : Critical L)
    {t : ℝ} (ht : 0 < t) : kdVAxisResolvent hc t = complexify (R.resolvent t) := by
  ext1 f
  obtain ⟨hg,he⟩ := R.complex_resolvent ht f
  apply Eq.symm
  apply ((kdVAxisResolvent_positive hc ht).2 ..).mp
  have hf : f-t • complexify (R.resolvent t) f = complexify (R.K t) f := by
    exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm ..))
  rwa [hf]

theorem ShiftFamily.axis_zero_eq {L : ℝ} (R : ShiftFamily L) (hc : Critical L) :
    kdVAxisResolvent hc 0 = complexify R.G := by
  ext1 f
  apply Eq.symm
  apply (kdVAxisResolvent_zero hc ..).mp
  exact ⟨(R.graph ..).mpr (complexify_parts ..).1,(R.graph ..).mpr (complexify_parts ..).2⟩

/-- Complexification is bounded also as a map of operator-norm spaces. This
allows the actual integral to be taken directly in the complex operator space. -/
def complexifyCLM (L : ℝ) : (IntervalL2 L →L[ℝ] IntervalL2 L) →L[ℝ] (IntervalCL2 L →L[ℂ] IntervalCL2 L) := by
  let U : (IntervalL2 L →L[ℝ] IntervalL2 L) →ₗ[ℝ] (IntervalCL2 L →L[ℂ] IntervalCL2 L) := {
    toFun := complexify
    map_add' := fun A B => by ext1 x; exact (extendAt x).map_add A B
    map_smul' := fun a A => by ext1 x; exact (extendAt x).map_smul a A }
  apply U.mkContinuous (‖embedReal L‖*(‖rePart L‖ + ‖imPart L‖))
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖embedReal L (A (rePart L f)) + Complex.I • embedReal L (A (imPart L f))‖ ≤ _
  calc
    _ ≤ ‖embedReal L (A (rePart L f))‖ + ‖embedReal L (A (imPart L f))‖ := by simpa [norm_smul] using norm_add_le (embedReal L (A (rePart L f))) (Complex.I • embedReal L (A (imPart L f)))
    _ ≤ ‖embedReal L‖*(‖A‖*(‖rePart L‖*‖f‖))+‖embedReal L‖*(‖A‖*(‖imPart L‖*‖f‖)) := by
      apply add_le_add <;> apply ((embedReal L).le_opNorm _).trans <;> gcongr <;> apply (A.le_opNorm _).trans <;> gcongr <;> apply ContinuousLinearMap.le_opNorm
    _ = _ := by ring

/-- The independently specified negative power of order `β∈(0,1)` is the
operator-norm Bochner integral of the genuine complex resolvent on `(0,∞)`. -/
def kdVNegativeFraction {L : ℝ} (hc : Critical L) (β : ℝ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  (Real.sin (Real.pi*β)/Real.pi) • ∫ t in Ioi 0, t^(-β) • kdVAxisResolvent hc t

private theorem kernel_eq_complex {L β : ℝ} (hc : Critical L) (R : ShiftFamily L) :
    (fun t : ℝ => t^(-β) • kdVAxisResolvent hc t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => complexifyCLM L (R.kernel (1-β) t) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [R.axis_eq hc ht,ShiftFamily.kernel,map_smul,show 1-β-1 = -β by ring]
  rfl

theorem kdVNegativeFraction_integrable {L β : ℝ} (hc : Critical L) (hb : β ∈ Ioo 0 1) :
    IntegrableOn (fun t : ℝ => t^(-β) • kdVAxisResolvent hc t) (Ioi 0) := by
  obtain ⟨R⟩ := shifts_exist hc
  have h : 1-β ∈ Ioo 0 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  exact ((complexifyCLM L).integrable_comp (R.kernel_integrable h)).congr (kernel_eq_complex hc R).symm

theorem ShiftFamily.negativeFraction_eq {L β : ℝ} (R : ShiftFamily L) (hc : Critical L)
    (hb : β ∈ Ioo 0 1) : kdVNegativeFraction hc β = complexify (R.regularizedPower (1-β)) := by
  have h : 1-β ∈ Ioo 0 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  change _ = complexifyCLM L (R.regularizedPower (1-β))
  rw [kdVNegativeFraction,integral_congr_ae (kernel_eq_complex hc R),
    (complexifyCLM L).integral_comp_comm (R.kernel_integrable h),ShiftFamily.regularizedPower,map_smul,
    show Real.pi*(1-β)=Real.pi-Real.pi*β by ring,Real.sin_pi_sub]

end KdV
