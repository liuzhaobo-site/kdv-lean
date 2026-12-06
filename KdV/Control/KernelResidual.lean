module

public import KdV.Control.TimeDelay

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

abbrev KernelData (L : ℝ) := ℝ × IntervalL2 L × IntervalL2 L

def AdjointKernel.load {L : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ)
    (a da : ℝ) (d : KernelData L) : ℝ :=
  d.1*(a*W.p L)+(da*⟪W.state,d.2.1⟫+a*⟪testState χ,d.2.1⟫+a*⟪W.state,d.2.2⟫)

theorem AdjointKernel.probe {L : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ)
    (y : IntervalL2 L) (a b : ℝ) :
    (∫ x,y x*(b*W.w x+a*χ x) ∂intervalMeasure L) = b*⟪W.state,y⟫+a*⟪testState χ,y⟫ := by
  have iw := interval_mul_integrable W.state y W.state_ae
  have iz := interval_mul_integrable (testState χ) y (smooth_memLp χ).coeFn_toLp
  calc
    _ = ∫ x,b*(y x*W.w x)+a*(y x*χ x) ∂intervalMeasure L := integral_congr_ae (ae_of_all _ (fun x => by ring))
    _ = _ := by
      rw [integral_add (iw.const_mul b) (iz.const_mul a),integral_const_mul,integral_const_mul,
        ← intervalInner_eq W.state y W.state_ae,← intervalInner_eq (testState χ) y (smooth_memLp χ).coeFn_toLp]
      rfl

private theorem kernel_terms {L S : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 S))
    (u : IntervalL2 S) (q : KdVForcing L S) :
    Integrable (fun t => u t*(a t*W.p L)) (intervalMeasure S) ∧
    Integrable (fun t => deriv a t*⟪W.state,y t⟫+a t*⟪testState χ,y t⟫+a t*⟪W.state,q t⟫) (intervalMeasure S) := by
  have h₁ : MemLp (fun t => a t*W.p L) 2 (intervalMeasure S) := segment_memLp _ (ha.continuous.mul continuous_const)
  have h₂ : MemLp (deriv a) 2 (intervalMeasure S) := segment_memLp _ (contDiff_infty_iff_deriv.mp ha).2.continuous
  have h₃ : MemLp a 2 (intervalMeasure S) := segment_memLp _ ha.continuous
  have h₄ : Integrable (fun t => ⟪W.state,q t⟫) (intervalMeasure S) :=
    (innerSL ℝ W.state).integrable_comp (memLp_one_iff_integrable.mp (Lp.memLp q))
  exact ⟨(Lp.memLp u).integrable_mul h₁,((h₂.integrable_mul
    (continuousOn_interval_memLp (continuousOn_const.inner hy))).add
    (h₃.integrable_mul (continuousOn_interval_memLp (continuousOn_const.inner hy)))).add
    ((segment_memLp (T := S) ⊤ ha.continuous).integrable_mul (memLp_one_iff_integrable.mpr h₄))⟩

theorem AdjointKernel.load_integrable {L S : ℝ} {χ : SmoothInput L} (W : AdjointKernel χ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 S))
    (u : IntervalL2 S) (q : KdVForcing L S) :
    Integrable (fun t => W.load (a t) (deriv a t) (u t,y t,q t)) (intervalMeasure S) :=
  (kernel_terms W ha hy u q).1.add (kernel_terms W ha hy u q).2

/-- Scalar weak residual against an arbitrary smooth time coefficient and a
spatial adjoint kernel, with either zero initial state or zero test trace at 0. -/
theorem AdjointKernel.forced_integral {L S : ℝ} (hL : 0 < L) (hS : 0 < S) {χ : SmoothInput L}
    (W : AdjointKernel χ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (haS : a S = 0)
    {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 S)) {x₀ : IntervalL2 L} {u : IntervalL2 S}
    {q : KdVForcing L S} (h0 : x₀ = 0 ∨ a 0 = 0) (H : ForcedWeak L S (x₀,u) q y) :
    (∫ t,W.load (a t) (deriv a t) (u t,y t,q t) ∂intervalMeasure S) = 0 := by
  let φ := W.timeTest a
  have J := H φ (W.isAdjointTest hL ha haS)
  have I : (∫ x,x₀ x*φ (0,x) ∂intervalMeasure L) = 0 := by
    rcases h0 with he|he
    · subst x₀
      exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono
        (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
    · simp [φ,timeTest,he]
  change (∫ x,x₀ x*φ (0,x) ∂intervalMeasure L) + (∫ t,u t*dxField L 1 φ t L ∂intervalMeasure S) + _ = 0 at J
  rw [I,zero_add] at J
  unfold load
  rw [integral_add (kernel_terms W ha hy u q).1 (kernel_terms W ha hy u q).2]
  refine Eq.trans (congrArg₂ (·+·) ?_ ?_) J
  · apply integral_congr_ae
    apply ae_of_all
    intro t
    change u t*(a t*W.p L) = u t*dxField L 1 (W.timeTest a) t L
    rw [W.dx_timeTest hL a t (right_mem_Icc.mpr hL.le),iteratedDeriv_one,(W.dw L).deriv]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have Iw := interval_mul_integrable W.state (q t) W.state_ae
    have I₁ : Integrable (fun x => y t x*(deriv a t*W.w x+a t*χ x)) (intervalMeasure L) :=
      (Lp.memLp (y t)).integrable_mul (((continuousOn_interval_memLp W.sw.continuous.continuousOn).const_mul _).add
        ((smooth_memLp χ).const_mul _))
    calc
      _ = ∫ x,y t x*(deriv a t*W.w x+a t*χ x) + a t*(q t x*W.w x) ∂intervalMeasure L := by
        rw [integral_add I₁ (Iw.const_mul _),W.probe,integral_const_mul,← intervalInner_eq W.state (q t) W.state_ae]; rfl
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        rw [W.timeTest_rate hL hS ha (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)]
        dsimp [φ,timeTest]; ring

end KdV
