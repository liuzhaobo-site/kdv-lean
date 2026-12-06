module

public import KdV.Operator.Shifts
public import KdV.Operator.SobolevDomain
public import KdV.Moment.Green
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
namespace KdV
open Set Real MeasureTheory intervalIntegral
open scoped ContDiff RealInnerProductSpace

/-- The adjoint boundary solution of Dw=χ has the derivative trace at the left. -/
structure AdjointKernel {L : ℝ} (χ : SmoothInput L) where
  w : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  sw : ContDiff ℝ ∞ w
  sp : ContDiff ℝ ∞ p
  sq : ContDiff ℝ ∞ q
  dw : ∀ x, HasDerivAt w (p x) x
  dp : ∀ x, HasDerivAt p (q x) x
  dq : ∀ x, HasDerivAt q (χ x-p x) x
  boundary : w 0 = 0 ∧ w L = 0 ∧ p 0 = 0

private theorem smooth_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ t in 0..x, f t) := by
  have hd (x : ℝ) := integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
    hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,?_⟩
  rwa [show deriv (fun x => ∫ t in 0..x, f t) = f from funext (fun x => (hd x).deriv)]

/-- Variation of constants anchored at the reflected end. -/
theorem adjointKernel_exists {L : ℝ} (hc : Critical L) (χ : SmoothInput L) : Nonempty (AdjointKernel χ) := by
  let A : ℝ := -greenV 0 0 χ L / (1-cos L)
  have sc : ContDiff ℝ ∞ (greenC 0 χ) := smooth_primitive (χ.contDiff.mul contDiff_cos)
  have ss : ContDiff ℝ ∞ (greenS 0 χ) := smooth_primitive (χ.contDiff.mul contDiff_sin)
  have sf := smooth_primitive χ.contDiff
  have sq : ContDiff ℝ ∞ (greenQ 0 A χ) := by unfold greenQ; fun_prop
  have sp : ContDiff ℝ ∞ (greenP 0 A χ) := by unfold greenP; fun_prop
  have sw : ContDiff ℝ ∞ (greenV 0 A χ) := by unfold greenV; fun_prop
  have dprim {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) : HasDerivAt (fun b => ∫ t in 0..b, f t) (f x) x :=
    integral_hasDerivAt_right (h.intervalIntegrable 0 x) h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have jets (x : ℝ) : HasDerivAt (greenV 0 A χ) (greenP 0 A χ x) x ∧
      HasDerivAt (greenP 0 A χ) (greenQ 0 A χ x) x ∧ HasDerivAt (greenQ 0 A χ) (χ x-greenP 0 A χ x) x := by
    have dc := dprim (χ.contDiff.continuous.mul continuous_cos) x
    have ds := dprim (χ.contDiff.continuous.mul continuous_sin) x
    have D := (hasDerivAt_id x).sub_const 0
    have q := (((D.cos.const_mul A).add ((hasDerivAt_cos x).mul dc)).add ((hasDerivAt_sin x).mul ds))
    have p := (((D.sin.const_mul A).add ((hasDerivAt_sin x).mul dc)).sub ((hasDerivAt_cos x).mul ds))
    have hq : HasDerivAt (greenQ 0 A χ) (χ x-greenP 0 A χ x) x := by
      convert q using 1
      · rfl
      · simp only [greenP,greenC,greenS,id_eq,mul_one,Pi.mul_apply]
        linear_combination -χ x * Real.sin_sq_add_cos_sq x
    have hp : HasDerivAt (greenP 0 A χ) (greenQ 0 A χ x) x := by
      convert p using 1
      · rfl
      · simp only [greenQ,greenC,greenS,id_eq,mul_one,Pi.mul_apply]; ring
    refine ⟨?_,hp,hq⟩
    convert ((dprim χ.contDiff.continuous x).const_add A).sub hq using 1
    · rfl
    · ring
  refine ⟨⟨_,_,_,sw,sp,sq,fun x => (jets x).1,fun x => (jets x).2.1,fun x => (jets x).2.2,
    ?_,?_,?_⟩⟩
  · simp [greenV,greenQ,greenC,greenS]
  · simp [A,greenV,greenQ]
    field_simp [sub_ne_zero.mpr (Ne.symm (critical_cos_ne_one hc))]
    ring
  · simp [greenP,greenC,greenS]

def AdjointKernel.state {L : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ) : IntervalL2 L :=
  (continuousOn_interval_memLp W.sw.continuous.continuousOn).toLp

theorem AdjointKernel.state_ae {L : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ) :
    ⇑W.state =ᵐ[intervalMeasure L] W.w := (continuousOn_interval_memLp W.sw.continuous.continuousOn).coeFn_toLp

theorem AdjointKernel.green_pair {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {χ : SmoothInput L} (W : AdjointKernel χ) (f : IntervalL2 L) :
    ⟪R.G f,testState χ⟫ = -⟪f,W.state⟫ := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  let A := greenParameter L f
  let v := greenV L A f
  let p := greenP L A f
  let q := greenQ L A f
  obtain ⟨x,H,hx⟩ := operatorGraph_green hL (critical_cos_ne_one hc) f
  have hr := (R.graph _ _).mp H
  subst x
  have hf : IntervalIntegrable (⇑f) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]; exact (Lp.memLp f).integrable (by norm_num)
  obtain ⟨hv,hp,hq⟩ := ac_green hf A
  have ac {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : AbsolutelyContinuousOnInterval g 0 L :=
    (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  let F := Moment.greenFlux v p q W.w W.p W.q
  have hAc : AbsolutelyContinuousOnInterval F 0 L :=
    (((hv.fun_mul (ac W.sw)).add (hq.fun_mul (ac W.sw))).sub (hp.fun_mul (ac W.sp))).add (hv.fun_mul (ac W.sq))
  have hD : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt F (f t*W.w t + v t*χ t) t := by
    filter_upwards [ae_green hf A] with t ht hi
    obtain ⟨d0,d1,d2⟩ := ht hi
    convert Moment.greenFlux_derivative d0 d1 d2 (W.dw t) (W.dp t) (W.dq t) using 1
    dsimp [v,p]; ring
  have J := ac_primitive hL.le hAc hD (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
  obtain ⟨v0,vL,pL⟩ := green_boundary (critical_cos_ne_one hc) f
  change v 0 = 0 at v0
  change v L = 0 at vL
  change p L = 0 at pL
  obtain ⟨w0,wL,p0⟩ := W.boundary
  simp only [F,Moment.greenFlux,w0,wL,p0,pL,v0,vL,mul_zero,zero_mul,add_zero,sub_zero] at J
  rw [integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at J
  have I1 : Integrable (fun t => f t*W.w t) (intervalMeasure L) :=
    (Lp.memLp f).integrable_mul (continuousOn_interval_memLp W.sw.continuous.continuousOn)
  have Iv : MemLp v 2 (intervalMeasure L) := (Lp.memLp (R.G f)).ae_eq hx
  have I2 : Integrable (fun t => v t*χ t) (intervalMeasure L) := Iv.integrable_mul (smooth_memLp χ)
  rw [MeasureTheory.integral_add I1 I2] at J
  have H1 : ⟪f,W.state⟫ = ∫ t, f t*W.w t ∂intervalMeasure L := by
    rw [L2.inner_def]
    exact MeasureTheory.integral_congr_ae (W.state_ae.mono (fun t ht => by simp [ht,mul_comm]))
  have H2 : ⟪R.G f,testState χ⟫ = ∫ t, v t*χ t ∂intervalMeasure L := by
    rw [L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hx,(smooth_memLp χ).coeFn_toLp] with t ht ha
    change testState χ t = χ t at ha
    change (testState χ t)*((R.G f) t) = v t*χ t
    change R.G f t = v t at ht
    rw [ha,ht,mul_comm]
  rw [H1,H2]; linarith only [J]

def AdjointKernel.timeTest {L : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ)
    (a : ℝ → ℝ) (z : ℝ×ℝ) : ℝ := a z.1*W.w z.2

theorem AdjointKernel.dx_timeTest {L : ℝ} (hL : 0 < L) {χ : SmoothInput L}
    (W : AdjointKernel χ) (a : ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) (n : ℕ) :
    dxField L n (W.timeTest a) t x = a t*iteratedDeriv n W.w x := by
  change iteratedDerivWithin n (fun s => a t*W.w s) (Icc 0 L) x = _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
    (contDiffAt_const.mul (W.sw.contDiffAt.of_le (by simp))) hx,iteratedDeriv_const_mul_field]

theorem AdjointKernel.isAdjointTest {L T : ℝ} (hL : 0 < L) {χ : SmoothInput L}
    (W : AdjointKernel χ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hT : a T = 0) :
    AdjointTest L T (W.timeTest a) := by
  refine ⟨?_,fun x _ => by simp [timeTest,hT],?_⟩
  · apply ContDiff.contDiffOn
    unfold timeTest
    exact ((ha.comp contDiff_fst).mul (W.sw.comp contDiff_snd)).of_le (by simp)
  · intro t _
    obtain ⟨h0,h1,h2⟩ := W.boundary
    refine ⟨by simp [timeTest,h0],by simp [timeTest,h1],?_⟩
    rw [W.dx_timeTest hL a t (left_mem_Icc.mpr hL.le),iteratedDeriv_one,(W.dw 0).deriv,h2,mul_zero]

theorem AdjointKernel.timeTest_rate {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {χ : SmoothInput L} (W : AdjointKernel χ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    dtField T (W.timeTest a) t x+dxField L 1 (W.timeTest a) t x+
      dxField L 3 (W.timeTest a) t x = deriv a t*W.w x+a t*χ x := by
  have hd : dtField T (W.timeTest a) t x = deriv a t*W.w x := by
    change derivWithin (fun s => a s*W.w x) (Icc 0 T) t = _
    exact ((ha.differentiable (by simp) t).hasDerivAt.mul_const (W.w x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
  have d0 : deriv W.w = W.p := funext (fun z => (W.dw z).deriv)
  have d1 : deriv W.p = W.q := funext (fun z => (W.dp z).deriv)
  have d3 : iteratedDeriv 3 W.w x = χ x-W.p x := by
    simpa only [show 3=2+1 by rfl,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero,d0,d1] using (W.dq x).deriv
  rw [hd,W.dx_timeTest hL a t hx,W.dx_timeTest hL a t hx,iteratedDeriv_one,d0,d3]
  ring

end KdV
