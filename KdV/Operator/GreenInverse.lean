module

public import KdV.Operator.Resolvent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section

namespace KdV
open Real Set MeasureTheory intervalIntegral

/-- Terminally anchored variation of constants for v′+v′′′=f. -/
def greenC (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in L..x, f t * cos t
def greenS (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in L..x, f t * sin t

def greenQ (L A : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  A*cos (x-L) + cos x * greenC L f x + sin x * greenS L f x

def greenP (L A : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  A*sin (x-L) + sin x * greenC L f x - cos x * greenS L f x

def greenV (L A : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  A + (∫ t in L..x, f t) - greenQ L A f x

def greenParameter (L : ℝ) (f : ℝ → ℝ) := - greenV L 0 f 0 / (1-cos L)

theorem green_boundary {L : ℝ} (h : cos L ≠ 1) (f : ℝ → ℝ) :
    let A := greenParameter L f
    greenV L A f 0 = 0 ∧ greenV L A f L = 0 ∧ greenP L A f L = 0 := by
  dsimp only
  constructor
  · simp [greenV,greenQ,greenParameter,greenC,greenS,cos_neg]
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring
  · simp [greenV,greenP,greenQ,greenC,greenS]

private theorem continuousOn_memIntervalL2 {L : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L)) :
    MemLp g 2 (intervalMeasure L) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  apply MemLp.of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

theorem ac_green {L : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 L) (A : ℝ) :
    AbsolutelyContinuousOnInterval (greenV L A f) 0 L ∧
    AbsolutelyContinuousOnInterval (greenP L A f) 0 L ∧
    AbsolutelyContinuousOnInterval (greenQ L A f) 0 L := by
  have hC := (hf.mul_continuousOn continuous_cos.continuousOn).absolutelyContinuousOnInterval_intervalIntegral
    (c := L) (by simp)
  have hS := (hf.mul_continuousOn continuous_sin.continuousOn).absolutelyContinuousOnInterval_intervalIntegral
    (c := L) (by simp)
  have hc : AbsolutelyContinuousOnInterval cos 0 L := contDiff_cos.contDiffOn.absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval sin 0 L := contDiff_sin.contDiffOn.absolutelyContinuousOnInterval
  have h0 : AbsolutelyContinuousOnInterval (fun x : ℝ => A*cos (x-L)) 0 L :=
    (show ContDiffOn ℝ 1 _ _ by fun_prop).absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => A*sin (x-L)) 0 L :=
    (show ContDiffOn ℝ 1 _ _ by fun_prop).absolutelyContinuousOnInterval
  have hq : AbsolutelyContinuousOnInterval (greenQ L A f) 0 L :=
    (h0.add (hc.fun_mul hC)).add (hs.fun_mul hS)
  have hp : AbsolutelyContinuousOnInterval (greenP L A f) 0 L :=
    (h1.add (hs.fun_mul hC)).sub (hc.fun_mul hS)
  have hcst : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) 0 L :=
    contDiffOn_const.absolutelyContinuousOnInterval
  exact ⟨(hcst.add (hf.absolutelyContinuousOnInterval_intervalIntegral (c := L) (by simp))).sub hq,hp,hq⟩

theorem ae_green {L : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 L) (A : ℝ) :
    ∀ᵐ x, x ∈ uIcc 0 L →
      HasDerivAt (greenV L A f) (greenP L A f x) x ∧
      HasDerivAt (greenP L A f) (greenQ L A f x) x ∧
      HasDerivAt (greenQ L A f) (f x - greenP L A f x) x := by
  have hC := (hf.mul_continuousOn continuous_cos.continuousOn).ae_hasDerivAt_integral
  have hS := (hf.mul_continuousOn continuous_sin.continuousOn).ae_hasDerivAt_integral
  filter_upwards [hC,hS,hf.ae_hasDerivAt_integral] with x hc hs h0 hxi
  have hc' := hc hxi L (by simp)
  have hs' := hs hxi L (by simp)
  have dx := (hasDerivAt_id x).sub_const L
  have drq := (((dx.cos.const_mul A).add ((hasDerivAt_cos x).mul hc')).add ((hasDerivAt_sin x).mul hs'))
  have drp := (((dx.sin.const_mul A).add ((hasDerivAt_sin x).mul hc')).sub ((hasDerivAt_cos x).mul hs'))
  have hq : HasDerivAt (greenQ L A f) (f x - greenP L A f x) x := by
    convert drq using 1
    · rfl
    · simp only [greenP,greenC,greenS, id_eq, mul_one]
      linear_combination -f x * Real.sin_sq_add_cos_sq x
  have hp : HasDerivAt (greenP L A f) (greenQ L A f x) x := by
    convert drp using 1
    · rfl
    · simp only [greenQ, greenC, greenS, id_eq, mul_one]; ring
  refine ⟨?_,hp,hq⟩
  convert ((h0 hxi L (by simp)).const_add A).sub hq using 1
  · rfl
  · ring

theorem ac_primitive {L : ℝ} (hL : 0 ≤ L) {g gp : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 L)
    (hd : ∀ᵐ x, x ∈ uIcc 0 L → HasDerivAt g (gp x) x) {b : ℝ} (hb : b ∈ Icc 0 L) :
    g b - g 0 = ∫ t in 0..b, gp t := by
  have hi : uIcc 0 b ⊆ uIcc 0 L := by rw [uIcc_of_le hb.1,uIcc_of_le hL]; exact Icc_subset_Icc_right hb.2
  rw [← (hg.mono hi).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with x hx hxb
  exact (hx (hi (uIoc_subset_uIcc hxb))).deriv

/-- A concrete right inverse for every L² forcing in the real KdV operator graph. -/
theorem operatorGraph_green {L : ℝ} (hL : 0 < L) (hn : cos L ≠ 1) (f : IntervalL2 L) :
    ∃ x : IntervalL2 L, OperatorGraph L x f ∧
      ⇑x =ᵐ[intervalMeasure L] greenV L (greenParameter L f) f := by
  let A := greenParameter L f
  have hIf : IntervalIntegrable (⇑f) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp f).integrable (by norm_num)
  obtain ⟨hv,hp,hq⟩ := ac_green hIf A
  have hvM := continuousOn_memIntervalL2 (show ContinuousOn (greenV L A f) (Icc 0 L) by
    simpa [uIcc_of_le hL.le] using hv.continuousOn)
  have hpM := continuousOn_memIntervalL2 (show ContinuousOn (greenP L A f) (Icc 0 L) by
    simpa [uIcc_of_le hL.le] using hp.continuousOn)
  obtain ⟨hv0,hvL,hpL⟩ := green_boundary hn f
  refine ⟨hvM.toLp, ?_, hvM.coeFn_toLp⟩
  refine ⟨greenV L A f, greenP L A f, greenQ L A f, fun t => f t - greenP L A f t,
    (Lp.memLp f).sub hpM, hvM.coeFn_toLp, .of_forall (fun t => by ring), hv0,hvL,hpL,?_⟩
  have hd := ae_green hIf A
  intro b hb
  exact ⟨ac_primitive hL.le hv (hd.mono fun _ h h' => (h h').1) hb,
    ac_primitive hL.le hp (hd.mono fun _ h h' => (h h').2.1) hb,
    ac_primitive hL.le hq (hd.mono fun _ h h' => (h h').2.2) hb⟩

end KdV
