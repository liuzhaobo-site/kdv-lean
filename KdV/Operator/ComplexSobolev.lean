module

public import KdV.Operator.SobolevDomain
public import KdV.Operator.ComplexGraph

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

def complexPair {L : ℝ} (φ : SmoothInput L) (u : ℝ → ℂ) : ℂ :=
  ∫ x, (φ x : ℂ)*u x ∂intervalMeasure L

/-- The complex Bochner-valued distributional derivative, evaluated on all
real test functions of the spatial variable. -/
def HasIntervalComplexWeakDeriv (L : ℝ) (u v : ℝ → ℂ) : Prop :=
  ∀ φ : SmoothInput L, complexPair (testDerivative φ) u = -complexPair φ v

private theorem complexPair_parts {L : ℝ} (φ : SmoothInput L) {u : ℝ → ℂ}
    (hu : MemLp u 2 (intervalMeasure L)) :
    (complexPair φ u).re = ∫ x, φ x*(u x).re ∂intervalMeasure L ∧
    (complexPair φ u).im = ∫ x, φ x*(u x).im ∂intervalMeasure L := by
  have hm : MemLp (fun x => (φ x : ℂ)) 2 (intervalMeasure L) := (smooth_memLp φ).ofReal
  have hi : Integrable (fun x => (φ x:ℂ)*u x) (intervalMeasure L) := hm.integrable_mul hu
  constructor
  · simpa [complexPair,Complex.mul_re] using (integral_re hi).symm
  · simpa [complexPair,Complex.mul_im] using (integral_im hi).symm

theorem complexWeakDeriv_iff_components {L : ℝ} {u v : ℝ → ℂ}
    (hu : MemLp u 2 (intervalMeasure L)) (hv : MemLp v 2 (intervalMeasure L)) :
    HasIntervalComplexWeakDeriv L u v ↔
    HasIntervalWeakDeriv L (fun x => (u x).re) (fun x => (v x).re) ∧
    HasIntervalWeakDeriv L (fun x => (u x).im) (fun x => (v x).im) := by
  constructor
  · intro h
    constructor <;> intro φ
    · exact (complexPair_parts (testDerivative φ) hu).1.symm.trans
        ((congrArg Complex.re (h φ)).trans (congrArg Neg.neg (complexPair_parts φ hv).1))
    · exact (complexPair_parts (testDerivative φ) hu).2.symm.trans
        ((congrArg Complex.im (h φ)).trans (congrArg Neg.neg (complexPair_parts φ hv).2))
  · rintro ⟨hr,hi⟩ φ
    exact Complex.ext ((complexPair_parts (testDerivative φ) hu).1.trans ((hr φ).trans (congrArg Neg.neg (complexPair_parts φ hv).1.symm)))
      ((complexPair_parts (testDerivative φ) hu).2.trans ((hi φ).trans (congrArg Neg.neg (complexPair_parts φ hv).2.symm)))

def HasComplexH3WeakJet (L : ℝ) (v p q d : ℝ → ℂ) : Prop :=
  MemLp v 2 (intervalMeasure L) ∧ MemLp p 2 (intervalMeasure L) ∧
  MemLp q 2 (intervalMeasure L) ∧ MemLp d 2 (intervalMeasure L) ∧
  HasIntervalComplexWeakDeriv L v p ∧ HasIntervalComplexWeakDeriv L p q ∧ HasIntervalComplexWeakDeriv L q d

theorem complexH3_iff_components {L : ℝ} (v p q d : ℝ → ℂ) :
    HasComplexH3WeakJet L v p q d ↔
    HasH3WeakJet L (Complex.re ∘ v) (Complex.re ∘ p) (Complex.re ∘ q) (Complex.re ∘ d) ∧
    HasH3WeakJet L (Complex.im ∘ v) (Complex.im ∘ p) (Complex.im ∘ q) (Complex.im ∘ d) := by
  constructor
  · rintro ⟨mv,mp,mq,md,hv,hp,hq⟩
    obtain ⟨vr,vi⟩ := (complexWeakDeriv_iff_components mv mp).mp hv
    obtain ⟨pr,pi⟩ := (complexWeakDeriv_iff_components mp mq).mp hp
    obtain ⟨qr,qi⟩ := (complexWeakDeriv_iff_components mq md).mp hq
    exact ⟨⟨mv.re,mp.re,mq.re,md.re,vr,pr,qr⟩,⟨mv.im,mp.im,mq.im,md.im,vi,pi,qi⟩⟩
  · rintro ⟨⟨mvr,mpr,mqr,mdr,vr,pr,qr⟩,⟨mvi,mpi,mqi,mdi,vi,pi,qi⟩⟩
    have mv : MemLp v 2 (intervalMeasure L) := memLp_re_im_iff.mp ⟨mvr,mvi⟩
    have mp : MemLp p 2 (intervalMeasure L) := memLp_re_im_iff.mp ⟨mpr,mpi⟩
    have mq : MemLp q 2 (intervalMeasure L) := memLp_re_im_iff.mp ⟨mqr,mqi⟩
    have md : MemLp d 2 (intervalMeasure L) := memLp_re_im_iff.mp ⟨mdr,mdi⟩
    exact ⟨mv,mp,mq,md,(complexWeakDeriv_iff_components mv mp).mpr ⟨vr,vi⟩,
      (complexWeakDeriv_iff_components mp mq).mpr ⟨pr,pi⟩,(complexWeakDeriv_iff_components mq md).mpr ⟨qr,qi⟩⟩

def ComplexSobolevKdVGraph (L : ℝ) (x f : IntervalCL2 L) : Prop :=
  ∃ v p q d : ℝ → ℂ, HasComplexH3WeakJet L v p q d ∧
    ⇑x =ᵐ[intervalMeasure L] v ∧ (∀ᵐ t ∂intervalMeasure L, f t = p t + d t) ∧
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn p (Icc 0 L) ∧ v 0 = 0 ∧ v L = 0 ∧ p L = 0

private def assemble (u w : ℝ → ℝ) (x : ℝ) : ℂ := ⟨u x,w x⟩

private theorem assemble_cont {L : ℝ} {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 L)) (hw : ContinuousOn w (Icc 0 L)) :
    ContinuousOn (assemble u w) (Icc 0 L) := by
  have he : assemble u w = fun x => (u x : ℂ) + (w x : ℂ)*Complex.I := by
    funext x
    exact (Complex.re_add_im (assemble u w x)).symm
  rw [he]
  fun_prop

/-- The actual complex L² KdV graph has precisely the complex distributional
H³ domain with all three endpoint traces from the manuscript. -/
theorem complexOperatorGraph_iff_sobolev {L : ℝ} (hL : 0 < L) (x f : IntervalCL2 L) :
    ComplexOperatorGraph L x f ↔ ComplexSobolevKdVGraph L x f := by
  rw [ComplexOperatorGraph,operatorGraph_iff_sobolev hL,operatorGraph_iff_sobolev hL]
  have xr : ⇑(rePart L x) =ᵐ[intervalMeasure L] fun t => (x t).re := Complex.reCLM.coeFn_compLpL x
  have xi : ⇑(imPart L x) =ᵐ[intervalMeasure L] fun t => (x t).im := Complex.imCLM.coeFn_compLpL x
  have fr : ⇑(rePart L f) =ᵐ[intervalMeasure L] fun t => (f t).re := Complex.reCLM.coeFn_compLpL f
  have fi : ⇑(imPart L f) =ᵐ[intervalMeasure L] fun t => (f t).im := Complex.imCLM.coeFn_compLpL f
  constructor
  · rintro ⟨⟨v,p,q,d,H,hx,hf,cv,cp,v0,vL,pL⟩,⟨w,a,b,c,K,hy,hg,cw,ca,w0,wL,aL⟩⟩
    refine ⟨assemble v w,assemble p a,assemble q b,assemble d c,(complexH3_iff_components ..).mpr ⟨H,K⟩,?_,?_,
      assemble_cont cv cw,assemble_cont cp ca,Complex.ext v0 w0,Complex.ext vL wL,Complex.ext pL aL⟩
    · filter_upwards [xr.symm.trans hx,xi.symm.trans hy] with t ht ht'
      exact Complex.ext ht ht'
    · filter_upwards [fr,fi,hf,hg] with t htr hti ht ht'
      exact Complex.ext (htr.symm.trans ht) (hti.symm.trans ht')
  · rintro ⟨v,p,q,d,H,hx,hf,cv,cp,v0,vL,pL⟩
    obtain ⟨hr,hi⟩ := (complexH3_iff_components ..).mp H
    refine ⟨⟨_,_,_,_,hr,xr.trans (hx.mono (fun t h => congrArg Complex.re h)),?_,
      Complex.continuous_re.comp_continuousOn cv,Complex.continuous_re.comp_continuousOn cp,
      congrArg Complex.re v0,congrArg Complex.re vL,congrArg Complex.re pL⟩,
      ⟨_,_,_,_,hi,xi.trans (hx.mono (fun t h => congrArg Complex.im h)),?_,
      Complex.continuous_im.comp_continuousOn cv,Complex.continuous_im.comp_continuousOn cp,
      congrArg Complex.im v0,congrArg Complex.im vL,congrArg Complex.im pL⟩⟩
    · filter_upwards [fr,hf] with t ht h; exact ht.trans (congrArg Complex.re h)
    · filter_upwards [fi,hf] with t ht h; exact ht.trans (congrArg Complex.im h)

end KdV
