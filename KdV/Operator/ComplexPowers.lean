module

public import KdV.Operator.ComplexGraph

@[expose] public section
noncomputable section

namespace KdV
open Set MeasureTheory

/-- Positive-axis resolvent solves the boundary graph on genuine complex L². -/
theorem ShiftFamily.complex_resolvent {L : ℝ} (R : ShiftFamily L) {t : ℝ} (ht : 0 < t)
    (f : IntervalCL2 L) :
    let v := complexify (R.resolvent t) f
    let w := complexify (R.K t) f
    ComplexOperatorGraph L v w ∧ t • v + w = f := by
  dsimp only
  obtain ⟨vr,vi⟩ := complexify_parts (R.resolvent t) f
  obtain ⟨wr,wi⟩ := complexify_parts (R.K t) f
  refine ⟨⟨(R.graph _ _).mpr ?_,(R.graph _ _).mpr ?_⟩,complex_ext ?_ ?_⟩
  · rw [vr,wr]; rfl
  · rw [vi,wi]; rfl
  · simp only [map_add,map_smul,vr,wr]
    exact (add_comm _ _).trans (R.right ht (rePart L f))
  · simp only [map_add,map_smul,vi,wi]
    exact (add_comm _ _).trans (R.right ht (imPart L f))

/-- Evaluation at a fixed complex state is continuous linear in the real operator. -/
def extendAt {L : ℝ} (f : IntervalCL2 L) :
    (IntervalL2 L →L[ℝ] IntervalL2 L) →L[ℝ] IntervalCL2 L :=
  (embedReal L).comp (ContinuousLinearMap.apply ℝ _ (rePart L f)) +
    Complex.I • (embedReal L).comp (ContinuousLinearMap.apply ℝ _ (imPart L f))

theorem extendAt_apply {L : ℝ} (f : IntervalCL2 L) (A : IntervalL2 L →L[ℝ] IntervalL2 L) :
    extendAt f A = complexify A f := rfl

/-- The complexified bounded numerator equals the actual complex-space
resolvent integral, with both ends of the Bochner integral controlled. -/
theorem ShiftFamily.complex_fractional_integral {L : ℝ} (R : ShiftFamily L)
    {α : ℝ} (hα : α ∈ Ioo 0 1) (f : IntervalCL2 L) :
    IntegrableOn (fun t : ℝ => t^(α-1) • complexify (R.resolvent t) f) (Ioi 0) ∧
    complexify (R.regularizedPower α) f =
      (Real.sin (Real.pi*α)/Real.pi) • ∫ t in Ioi 0, t^(α-1) • complexify (R.resolvent t) f := by
  have he : (fun t : ℝ => t^(α-1) • complexify (R.resolvent t) f) =
      (fun t => extendAt f (R.kernel α t)) := by
    funext t; rw [kernel,map_smul,extendAt_apply]
  rw [he]
  have hi := R.kernel_integrable hα
  refine ⟨(extendAt f).integrable_comp hi,?_⟩
  rw [← extendAt_apply,regularizedPower,map_smul,(extendAt f).integral_comp_comm hi]

/-- The complex regularized graph is stated via its two complex bounded factors. -/
def ShiftFamily.complexPowerGraph {L : ℝ} (R : ShiftFamily L) (s : ℝ) (x y : IntervalCL2 L) : Prop :=
  complexify (R.numerator s) x = complexify (R.denominator s) y

theorem ShiftFamily.complex_power_iff_components {L : ℝ} (R : ShiftFamily L) (s : ℝ)
    (x y : IntervalCL2 L) :
    R.complexPowerGraph s x y ↔ (rePart L x,rePart L y) ∈ R.powerGraph s ∧
      (imPart L x,imPart L y) ∈ R.powerGraph s := by
  rw [R.mem_powerGraph,R.mem_powerGraph]
  obtain ⟨rx,ix⟩ := complexify_parts (R.numerator s) x
  obtain ⟨ry,iy⟩ := complexify_parts (R.denominator s) y
  constructor
  · intro h
    exact ⟨rx.symm.trans ((congrArg (rePart L) h).trans ry),ix.symm.trans ((congrArg (imPart L) h).trans iy)⟩
  · intro h
    exact complex_ext (rx.trans (h.1.trans ry.symm)) (ix.trans (h.2.trans iy.symm))

theorem ShiftFamily.real_slice {L : ℝ} (R : ShiftFamily L) (s : ℝ) (x y : IntervalL2 L) :
    R.complexPowerGraph s (embedReal L x) (embedReal L y) ↔ (x,y) ∈ R.powerGraph s := by
  rw [R.complex_power_iff_components,re_embed,re_embed,im_embed,im_embed]
  exact and_iff_left ((R.powerGraph s).zero_mem : (0,0) ∈ R.powerGraph s)

end KdV
