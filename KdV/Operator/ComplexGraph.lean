module

public import KdV.Operator.PowerUniqueness
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set

abbrev IntervalCL2 (L : ℝ) := Lp ℂ 2 (intervalMeasure L)

def rePart (L : ℝ) : IntervalCL2 L →L[ℝ] IntervalL2 L := Complex.reCLM.compLpL 2 _
def imPart (L : ℝ) : IntervalCL2 L →L[ℝ] IntervalL2 L := Complex.imCLM.compLpL 2 _
def embedReal (L : ℝ) : IntervalL2 L →L[ℝ] IntervalCL2 L := Complex.ofRealCLM.compLpL 2 _

private theorem re_ae {L : ℝ} (f : IntervalCL2 L) :
    ⇑(rePart L f) =ᵐ[intervalMeasure L] fun x => (f x).re := Complex.reCLM.coeFn_compLpL f
private theorem im_ae {L : ℝ} (f : IntervalCL2 L) :
    ⇑(imPart L f) =ᵐ[intervalMeasure L] fun x => (f x).im := Complex.imCLM.coeFn_compLpL f
private theorem embed_ae {L : ℝ} (f : IntervalL2 L) :
    ⇑(embedReal L f) =ᵐ[intervalMeasure L] fun x => ((f x : ℝ) : ℂ) := Complex.ofRealCLM.coeFn_compLpL f

@[simp] theorem re_embed {L : ℝ} (f : IntervalL2 L) : rePart L (embedReal L f) = f := by
  apply Lp.ext
  filter_upwards [re_ae (embedReal L f), embed_ae f] with x hr he
  simp [hr,he]

@[simp] theorem im_embed {L : ℝ} (f : IntervalL2 L) : imPart L (embedReal L f) = 0 := by
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
  filter_upwards [im_ae (embedReal L f), embed_ae f] with x hi he
  simp [hi,he]

theorem complex_ext {L : ℝ} {f g : IntervalCL2 L} (hr : rePart L f = rePart L g)
    (hi : imPart L f = imPart L g) : f = g := by
  apply Lp.ext
  have h := re_ae f
  have k := im_ae f
  rw [hr] at h
  rw [hi] at k
  filter_upwards [h,k,re_ae g,im_ae g] with x hf hg h' k'
  exact Complex.ext (hf.symm.trans h') (hg.symm.trans k')

theorem re_complex_smul {L : ℝ} (a : ℂ) (f : IntervalCL2 L) :
    rePart L (a • f) = a.re • rePart L f - a.im • imPart L f := by
  apply Lp.ext
  filter_upwards [re_ae (a • f), Lp.coeFn_smul a f, re_ae f, im_ae f,
    Lp.coeFn_sub (a.re • rePart L f) (a.im • imPart L f),
    Lp.coeFn_smul a.re (rePart L f),Lp.coeFn_smul a.im (imPart L f)] with x h h' hr hi hsub h1 h2
  simp only [h,h',hsub,Pi.sub_apply,h1,h2,Pi.smul_apply,smul_eq_mul, Complex.mul_re,hr,hi]

theorem im_complex_smul {L : ℝ} (a : ℂ) (f : IntervalCL2 L) :
    imPart L (a • f) = a.re • imPart L f + a.im • rePart L f := by
  apply Lp.ext
  filter_upwards [im_ae (a • f),Lp.coeFn_smul a f,re_ae f,im_ae f,
    Lp.coeFn_add (a.re • imPart L f) (a.im • rePart L f),
    Lp.coeFn_smul a.re (imPart L f),Lp.coeFn_smul a.im (rePart L f)] with x h h' hr hi hadd h1 h2
  simp only [h,h',hadd,Pi.add_apply,h1,h2,Pi.smul_apply,smul_eq_mul,Complex.mul_im,hr,hi]

def realExtension {L : ℝ} (F : IntervalL2 L →L[ℝ] IntervalL2 L) :
    IntervalCL2 L →L[ℝ] IntervalCL2 L :=
  ((embedReal L).comp F).comp (rePart L) + Complex.I • (((embedReal L).comp F).comp (imPart L))

private theorem realExtension_parts {L : ℝ} (F : IntervalL2 L →L[ℝ] IntervalL2 L) (f : IntervalCL2 L) :
    rePart L (realExtension F f) = F (rePart L f) ∧ imPart L (realExtension F f) = F (imPart L f) := by
  simp [realExtension,re_complex_smul,im_complex_smul]

/-- Complexification on the actual complex L² space. -/
def complexify {L : ℝ} (F : IntervalL2 L →L[ℝ] IntervalL2 L) :
    IntervalCL2 L →L[ℂ] IntervalCL2 L where
  toFun := realExtension F
  map_add' := map_add _
  map_smul' a f := by
    apply complex_ext
    · simp only [(realExtension_parts ..).1, re_complex_smul, map_sub, map_smul,
        (realExtension_parts ..).2, RingHom.id_apply]
    · simp only [(realExtension_parts ..).2, im_complex_smul, map_add, map_smul,
        (realExtension_parts ..).1, RingHom.id_apply]
  cont := (realExtension F).continuous

theorem complexify_parts {L : ℝ} (F : IntervalL2 L →L[ℝ] IntervalL2 L) (f : IntervalCL2 L) :
    rePart L (complexify F f) = F (rePart L f) ∧ imPart L (complexify F f) = F (imPart L f) :=
  realExtension_parts F f

/-- Weak KdV graph with complex representatives split into their two real components. -/
def ComplexOperatorGraph (L : ℝ) (x f : IntervalCL2 L) : Prop :=
  OperatorGraph L (rePart L x) (rePart L f) ∧ OperatorGraph L (imPart L x) (imPart L f)

theorem complex_green_inverse {L : ℝ} (hc : Critical L) :
    ∃ G : IntervalCL2 L →L[ℂ] IntervalCL2 L, ∀ x f, ComplexOperatorGraph L x f ↔ x = G f := by
  obtain ⟨G,hG⟩ := real_green_inverse hc
  refine ⟨complexify G,?_⟩
  intro x f
  simp only [ComplexOperatorGraph,hG]
  obtain ⟨hr,hi⟩ := complexify_parts G f
  exact ⟨fun h => complex_ext (h.1.trans hr.symm) (h.2.trans hi.symm),fun h => h ▸ ⟨hr,hi⟩⟩

end KdV
