module

public import KdV.Control.KernelResidual
public import KdV.Control.SecondEnergyJet

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped RealInnerProductSpace

theorem AdjointKernel.shape_green {L : ℝ} (hL : 0 < L) {χ : SmoothInput L} (W : AdjointKernel χ) :
    ⟪W.state,slopeState L⟫+⟪testState χ,shapeState L⟫ = -W.p L := by
  let B := neumannShape L
  let P := neumannSlope L
  let C := fun _ : ℝ => 2/L
  have cB : Continuous B := by unfold B neumannShape; fun_prop
  have cP : Continuous P := by unfold P neumannSlope; fun_prop
  have H := Moment.airy_green_integral (a := 0) (b := L) (f := B) (f₁ := P) (f₂ := C)
    (f₃ := fun _ => 0) (h := W.w) (h₁ := W.p) (h₂ := W.q) (h₃ := fun t => χ t-W.p t)
    (fun x _ => ⟨(neumannShape_jets L x).1,(neumannShape_jets L x).2.1,(neumannShape_jets L x).2.2,W.dw x,W.dp x,W.dq x⟩)
    ((((cP.add continuous_const).mul W.sw.continuous).add
      (cB.mul (W.sp.continuous.add (χ.contDiff.continuous.sub W.sp.continuous)))).intervalIntegrable 0 L)
  obtain ⟨b0,bL,pL⟩ := neumannShape_traces hL
  change B 0=0 at b0
  change B L=0 at bL
  change P L=1 at pL
  obtain ⟨w0,wL,wp⟩ := W.boundary
  have hsum (t : ℝ) : W.p t+(χ t-W.p t) = χ t := by ring
  simp only [Moment.greenFlux,bL,b0,pL,w0,wL,wp,zero_mul,mul_zero,one_mul,add_zero,
    sub_zero,zero_sub,hsum] at H
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at H
  have e1 : ⟪W.state,slopeState L⟫ = ∫ x,P x*W.w x ∂intervalMeasure L := by
    rw [← innerSL_apply_apply (𝕜 := ℝ),intervalInner_eq _ _ W.state_ae]
    exact integral_congr_ae ((slopeState_ae L).mono (fun t ht => congrArg (· * W.w t) ht))
  have e2 : ⟪testState χ,shapeState L⟫ = ∫ x,B x*χ x ∂intervalMeasure L := by
    rw [← innerSL_apply_apply (𝕜 := ℝ),intervalInner_eq _ _ (smooth_memLp χ).coeFn_toLp]
    exact integral_congr_ae ((shapeState_ae L).mono (fun t ht => congrArg (· * χ t) ht))
  rw [e1,e2,← integral_add
    (f := fun x => P x * W.w x) (g := fun x => B x * χ x)
    ((continuousOn_interval_memLp cP.continuousOn).integrable_mul (continuousOn_interval_memLp W.sw.continuous.continuousOn))
    ((continuousOn_interval_memLp cB.continuousOn).integrable_mul (smooth_memLp χ))]
  exact H

private theorem continuous_weak_classical {T : ℝ} (hT : 0 < T) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (b t) (Icc 0 T) t) :
    HasIntervalWeakDeriv T a b := by
  apply (weakDeriv_iff_primitive hT (continuousOn_interval_memLp ha) (continuousOn_interval_memLp hb)).mpr
  refine ⟨a 0,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have si : uIcc 0 t ⊆ Icc 0 T := by rwa [uIcc_of_le ht.1.le]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le (ha.mono sub) (f' := b) (by
    intro s hs
    have hsi : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    exact (hd s (Ioo_subset_Icc_self hsi)).hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hsi) Ioo_subset_Icc_self))
    (hb.mono si).intervalIntegrable
  change a t = a 0 + ∫ s in 0..t, b s
  linarith

/-- A time-differentiable weak solution with continuous control and forcing
satisfies the actual homogeneous-boundary elliptic graph after subtraction of
the quadratic Neumann lifting. The initial state is arbitrary. -/
theorem forcedWeak_elliptic_slice {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    {x₀ : IntervalL2 L} {u : IntervalL2 T} {q : KdVForcing L T} {g : ℝ → ℝ} {y v Q : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T)) (cQ : ContinuousOn Q (Icc 0 T))
    (cg : ContinuousOn g (Icc 0 T)) (hu : ⇑u =ᵐ[intervalMeasure T] g) (hq : ⇑q =ᵐ[intervalMeasure T] Q)
    (dy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (v t) (Icc 0 T) t) (H : ForcedWeak L T (x₀,u) q y) :
    ∀ t ∈ Icc 0 T, OperatorGraph L (y t-g t • shapeState L) (Q t-v t-g t • slopeState L) := by
  obtain ⟨R⟩ := shifts_exist hc
  intro t ht
  apply (R.graph _ _).mpr
  apply (smoothControls_dense L).eq_of_inner_left ℝ
  rintro z ⟨χ,he⟩
  have hz : z = testState χ := Lp.ext (he.trans (smooth_memLp χ).coeFn_toLp.symm)
  subst z
  obtain ⟨W⟩ := adjointKernel_exists hc χ
  let A := fun s => ⟪W.state,y s⟫
  let V := fun s => ⟪W.state,v s⟫
  let B := fun s => g s*W.p L + ⟪testState χ,y s⟫ + ⟪W.state,Q s⟫
  have cA : ContinuousOn A (Icc 0 T) := continuousOn_const.inner cy
  have cV : ContinuousOn V (Icc 0 T) := continuousOn_const.inner cv
  have cB : ContinuousOn B (Icc 0 T) :=
    ((cg.mul continuousOn_const).add (continuousOn_const.inner cy)).add (continuousOn_const.inner cQ)
  have dw : HasIntervalWeakDeriv T A B := by
    intro a
    obtain ⟨a0,aT,_⟩ := test_iterate_boundary a 0
    have j := W.forced_integral hL hT a.contDiff aT cy (Or.inr a0) H
    have e : (∫ s,deriv a s*A s + a s*B s ∂intervalMeasure T) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) j
      filter_upwards [hu,hq] with s hs hq'
      dsimp only [A,B,AdjointKernel.load]; rw [hs,hq']; ring
    rw [integral_add (f := fun s => deriv a s*A s) (g := fun s => a s*B s)
      ((smooth_memLp (testDerivative a)).integrable_mul (continuousOn_interval_memLp cA))
      ((smooth_memLp a).integrable_mul (continuousOn_interval_memLp cB))] at e
    linarith only [e]
  have dv := continuous_weak_classical hT cA cV (fun s hs =>
    (innerSL ℝ W.state).hasFDerivAt.comp_hasDerivWithinAt s (dy s hs))
  have ep := interval_trace_unique hT (dv.unique (continuousOn_interval_memLp cV) (continuousOn_interval_memLp cB) dw) cV cB ht
  have eb := W.shape_green hL
  rw [W.green_pair hc R]
  simp only [inner_sub_left,real_inner_smul_left]
  dsimp only [V,B] at ep
  rw [real_inner_comm (testState χ) (y t),real_inner_comm (testState χ) (shapeState L),
    real_inner_comm W.state (Q t),real_inner_comm W.state (v t),real_inner_comm W.state (slopeState L)]
  linear_combination -ep - g t * eb

/-- The homogeneous elliptic graph required by the cylinder-source theorem is
automatic for a twice-time-differentiable actual nonlinear weak energy solution. -/
theorem SecondEnergyJet.controlledGraph_of_weak {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (U : SecondEnergyJet hL.le hT.le) {x₀ : IntervalL2 L} {u : IntervalL2 T} {g : ℝ → ℝ}
    (cg : ContinuousOn g (Icc 0 T)) (hu : ⇑u =ᵐ[intervalMeasure T] g)
    (hw : WeakIdentity L T x₀ u (energyCurve U.y) U.y.val.2) : U.ControlledGraph g := by
  let P := fun t => spatialProductCLM hL.le (U.p t) (U.p t)
  have cP : ContinuousOn P (Icc 0 T) := ((spatialProductCLM hL.le).continuous.comp_continuousOn U.p_cont).clm_apply U.p_cont
  let q := -(energyProductCLM hL.le hT.le U.y U.y)
  have hq : ⇑q =ᵐ[intervalMeasure T] fun t => -P t := by
    filter_upwards [Lp.coeFn_neg (energyProductCLM hL.le hT.le U.y U.y),
      (spatialProductCLM hL.le).coeFn_holder (r := 1) U.y.val.2 U.y.val.2,(U.p_slice hL).2] with t ht hp he
    change q t = -(energyProductCLM hL.le hT.le U.y U.y t) at ht
    change energyProductCLM hL.le hT.le U.y U.y t = spatialProductCLM hL.le (U.y.val.2 t) (U.y.val.2 t) at hp
    change q t = -(spatialProductCLM hL.le (U.p t) (U.p t))
    rw [ht,hp,he]
  have H : ForcedWeak L T (x₀,u) q (energyCurve U.y) := (forcedWeak_neg_product hL.le hT.le (x₀,u) U.y).mpr hw
  have j := forcedWeak_elliptic_slice hc hL hT (energyCurve_continuous U.y).continuousOn
    (energyCurve_continuous U.v).continuousOn cP.neg cg hu hq U.time H
  intro t ht
  convert j t ht using 2
  change -energyCurve U.v t-P t-g t • slopeState L = -P t-energyCurve U.v t-g t • slopeState L
  abel

end KdV
