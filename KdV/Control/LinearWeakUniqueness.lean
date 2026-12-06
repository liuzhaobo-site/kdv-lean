module

public import KdV.Operator.AdjointKernel
public import KdV.Operator.FractionalGraph
public import KdV.Control.WeakLimit
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem zero_residual {L T : ℝ} {y : ℝ → IntervalL2 L}
    (H : ForcedWeak L T 0 0 y) {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    (∫ t, ∫ x, y t x*(dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x)
      ∂intervalMeasure L ∂intervalMeasure T) = 0 := by
  have h := H φ hφ
  have i : (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  have b : (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure T)).mono (fun t ht => by simp only [ht,Pi.zero_apply,zero_mul]))
  change (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) +
    (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) + _ = 0 at h
  rw [i,b,zero_add,zero_add] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht
  change (0 : KdVForcing L T) t = 0 at ht
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
  change (0 : IntervalL2 L) x = 0 at hx
  change y t x*_ = y t x*_ + (0 : KdVForcing L T) t x*φ (t,x)
  rw [ht,hx,zero_mul,add_zero]

/-- The compactly time-supported product tests that determine the integrated
weak solution. These tests can be localized to any open time prefix. -/
def ZeroKernelTests (L T : ℝ) (y : ℝ → IntervalL2 L) : Prop :=
  ∀ (χ : SmoothInput L) (W : AdjointKernel χ) (a : SmoothInput T),
    (∫ t, ∫ x, y t x*(deriv a t * W.w x+a t*χ x) ∂intervalMeasure L ∂intervalMeasure T) = 0

private theorem zero_kernel_tests {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {y : ℝ → IntervalL2 L}
    (H : ForcedWeak L T 0 0 y) : ZeroKernelTests L T y := by
  intro χ W a
  obtain ⟨_,ha,_⟩ := test_iterate_boundary a 0
  change a T = 0 at ha
  refine Eq.trans (integral_congr_ae ?_) (zero_residual H (W.isAdjointTest hL a.contDiff ha))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  rw [W.timeTest_rate hL hT a.contDiff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)]

private theorem integrated_test {L T : ℝ} (hc : Critical L)
    (R : ShiftFamily L) {χ : SmoothInput L} (W : AdjointKernel χ) {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 T)) (H : ZeroKernelTests L T y) :
    HasIntervalWeakDeriv T (fun t => ⟪testState χ,R.G (y t)⟫) (fun t => -⟪testState χ,y t⟫) := by
  intro a
  let z := testState χ
  let U := fun t => ⟪z,R.G (y t)⟫
  let V := fun t => ⟪z,y t⟫
  have J := H χ W a
  have E (t : ℝ) :
      (∫ x, y t x*(deriv a t*W.w x+a t*χ x) ∂intervalMeasure L) = -(deriv a t*U t)+a t*V t := by
    have Iw := interval_mul_integrable W.state (y t) W.state_ae
    have Iz := interval_mul_integrable z (y t) (smooth_memLp χ).coeFn_toLp
    have e1 : (∫ x, y t x*W.w x ∂intervalMeasure L) = -U t := by
      rw [← intervalInner_eq W.state (y t) W.state_ae,innerSL_apply_apply]
      have e := W.green_pair hc R (y t)
      change ⟪W.state,y t⟫ = -⟪testState χ,R.G (y t)⟫
      linarith only [e,real_inner_comm (R.G (y t)) (testState χ),real_inner_comm (y t) W.state]
    have e2 : (∫ x,y t x*χ x ∂intervalMeasure L) = V t := (intervalInner_eq z (y t) (smooth_memLp χ).coeFn_toLp).symm
    calc
      _ = ∫ x, deriv a t*(y t x*W.w x)+a t*(y t x*χ x) ∂intervalMeasure L := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = _ := by rw [integral_add (Iw.const_mul _) (Iz.const_mul _),integral_const_mul,integral_const_mul,e1,e2,mul_neg]
  have hj : (∫ t, -(deriv a t*U t)+a t*V t ∂intervalMeasure T) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) J
    exact ae_of_all _ (fun t => (E t).symm)
  have hU : ContinuousOn U (Icc 0 T) := continuousOn_const.inner (R.G.continuous.comp_continuousOn hy)
  have hV : ContinuousOn V (Icc 0 T) := continuousOn_const.inner hy
  have Iu : Integrable (fun t => deriv a t*U t) (intervalMeasure T) :=
    (smooth_memLp (testDerivative a)).integrable_mul (continuousOn_interval_memLp hU)
  have Iv : Integrable (fun t => a t*V t) (intervalMeasure T) :=
    (smooth_memLp a).integrable_mul (continuousOn_interval_memLp hV)
  rw [integral_add (f := fun t => -(deriv a t*U t)) (g := fun t => a t*V t) Iu.neg Iv,integral_neg] at hj
  change (∫ t, deriv a t*U t ∂intervalMeasure T) = -(∫ t, a t*(-V t) ∂intervalMeasure T)
  simp only [mul_neg,integral_neg,neg_neg]
  linarith only [hj]

/-- Integrated zero-data weak equation holds at every time, in L² in space. -/
theorem ZeroKernelTests.integrated {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    (R : ShiftFamily L) {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T))
    (h0 : y 0 = 0) (hw : ZeroKernelTests L T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    R.G (y t) = -(∫ s in 0..t, y s) := by
  apply (smoothControls_dense L).eq_of_inner_right ℝ
  rintro z ⟨χ,hχ⟩
  have hz : z = testState χ := Lp.ext (hχ.trans (smooth_memLp χ).coeFn_toLp.symm)
  subst z
  obtain ⟨W⟩ := adjointKernel_exists hc χ
  have hU : ContinuousOn (fun s => ⟪testState χ,R.G (y s)⟫) (Icc 0 T) :=
    continuousOn_const.inner (R.G.continuous.comp_continuousOn hy)
  have hV : ContinuousOn (fun s => -⟪testState χ,y s⟫) (Icc 0 T) := (continuousOn_const.inner hy).neg
  have j := weakDeriv_trace_fundamental hT hU (continuousOn_interval_memLp hV) (integrated_test hc R W hy hw) t ht
  have hInt : IntervalIntegrable y volume 0 t := (hy.mono (by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  simp only [h0,map_zero,inner_zero_right,sub_zero,intervalIntegral.integral_neg] at j
  rw [inner_neg_right,j]
  exact congrArg Neg.neg ((innerSL ℝ (testState χ)).intervalIntegral_comp_comm hInt)

/-- Zero initial value, zero Neumann input and zero source determine the zero
trajectory among all time-continuous L² weak solutions. -/
theorem ZeroKernelTests.zero_trajectory {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 = 0)
    (hw : ZeroKernelTests L T y) : EqOn y 0 (Icc 0 T) := by
  obtain ⟨R⟩ := shifts_exist hc
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  let F := fun t => ∫ s in 0..t, y s
  have hInt : IntegrableOn y (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]; exact hy.integrableOn_compact isCompact_Icc
  have hFc : ContinuousOn F (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using (intervalIntegral.continuousOn_primitive_interval hInt)
  have hD {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt F (y t) t := by
    have yo := hy.mono Ioo_subset_Icc_self
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hy.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    · exact yo.stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact yo.continuousAt (isOpen_Ioo.mem_nhds ht)
  have A : AntitoneOn (fun t => ‖F t‖^2) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (hFc.norm.pow 2)
    · rw [interior_Icc]
      exact fun t ht => (hD ht).norm_sq.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change deriv (fun t => ‖F t‖^2) t ≤ 0
      rw [(hD ht).norm_sq.deriv]
      have he : F t = -R.G (y t) := by
        rw [hw.integrated hc hT R hy h0 (Ioo_subset_Icc_self ht),neg_neg]
      rw [he,inner_neg_left,real_inner_comm]
      have hp := operator_energy hc ((R.graph (R.G (y t)) (y t)).mpr rfl)
      nlinarith only [hp,sq_nonneg (greenP L (greenParameter L (y t)) (y t) 0)]
  intro t ht
  have hn := A (left_mem_Icc.mpr hT.le) ht ht.1
  have hf : F 0 = 0 := by simp [F]
  change ‖F t‖^2 ≤ ‖F 0‖^2 at hn
  rw [hf,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hn
  have hz : F t = 0 := norm_eq_zero.mp (by nlinarith only [hn,norm_nonneg (F t)])
  apply R.G_injective hL
  change R.G (y t) = R.G 0
  rw [map_zero,hw.integrated hc hT R hy h0 ht]
  exact neg_eq_zero.mpr hz

theorem forcedWeak_integrated {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    (R : ShiftFamily L) {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T))
    (h0 : y 0 = 0) (hw : ForcedWeak L T 0 0 y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    R.G (y t) = -(∫ s in 0..t, y s) := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  exact (zero_kernel_tests hL hT hw).integrated hc hT R hy h0 ht

theorem forcedWeak_zero_unique {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 = 0)
    (hw : ForcedWeak L T 0 0 y) : EqOn y 0 (Icc 0 T) := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  exact (zero_kernel_tests hL hT hw).zero_trajectory hc hT hy h0

end KdV
