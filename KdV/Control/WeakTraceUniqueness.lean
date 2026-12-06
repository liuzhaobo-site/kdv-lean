module
public import KdV.Control.KernelResidual
public import KdV.Control.AdjointHigher
public import KdV.Control.EllipticRegularity

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

private theorem contOn_mem_time {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {y : ℝ → E} (hy : ContinuousOn y (Icc 0 T)) : MemLp y 2 (intervalMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  apply MemLp.of_bound ((hy.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Equal forcing and boundary data cancel already for continuous L²
trajectories, without either spatial boundary traces or an initial trace. -/
theorem forcedWeak_sub_curves {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {d : NeumannData L T} {q : KdVForcing L T} {y z : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (hy : ForcedWeak L T d q y) (hz : ForcedWeak L T d q z) :
    ForcedWeak L T 0 0 (y-z) := by
  intro φ hφ
  let k : SpaceTimeField := fun p => dtField T φ p.1 p.2 + dxField L 1 φ p.1 p.2 + dxField L 3 φ p.1 p.2
  obtain ⟨ht,hx⟩ := adjoint_first_partials hL hT hφ
  have hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L) := (ht.add hx).add (adjoint_third_spatial_cont hL hT hφ)
  obtain ⟨A,hA⟩ := rectPairing hL.le hT.le 2 2 hk
  obtain ⟨B,hB⟩ := rectPairing hL.le hT.le ⊤ 1 hφ.1.continuousOn
  have calcI (u : ℝ → IntervalL2 L) (mu : MemLp u 2 (intervalMeasure T)) (b : KdVForcing L T) :
      (∫ t, ∫ x, u t x*k (t,x) + b t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
        A mu.toLp+B b := by
    rw [(hA _).1,(hB _).1,← integral_add (hA _).2 (hB _).2]
    apply integral_congr_ae
    filter_upwards [mu.coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t he hm
    rw [he,integral_add (interval_mul_integrable _ _ (rectState_ae hL.le hT.le hk (Ioo_subset_Icc_self hm)))
      (interval_mul_integrable _ _ (rectState_ae hL.le hT.le hφ.1.continuousOn (Ioo_subset_Icc_self hm)))]
  have Y := hy φ hφ
  have Z := hz φ hφ
  have my := contOn_mem_time cy
  have mz := contOn_mem_time cz
  rw [calcI y my q] at Y
  rw [calcI z mz q] at Z
  have e0 : (∫ x,(0:IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  have e1 : (∫ t,(0:IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure T)).mono (fun t hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  change (∫ x,(0:IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) +
    (∫ t,(0:IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) + _ = 0
  rw [e0,e1,zero_add,zero_add,calcI (y-z) (my.sub mz) 0,MemLp.toLp_sub my mz,map_sub,map_zero,add_zero]
  linarith only [Y,Z]

private theorem kernel_trace_zero {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T))
    (H : ForcedWeak L T 0 0 y) {χ : SmoothInput L} (W : AdjointKernel χ) :
    ⟪W.state,y 0⟫ = 0 := by
  let A := fun t => ⟪W.state,y t⟫
  let B := fun t => ⟪testState χ,y t⟫
  have ca : ContinuousOn A (Icc 0 T) := continuousOn_const.inner cy
  have cb : ContinuousOn B (Icc 0 T) := continuousOn_const.inner cy
  have J (f : ℝ → ℝ) (cf : ContDiff ℝ ∞ f) (ft : f T=0) :
      (∫ t, deriv f t*A t + f t*B t ∂intervalMeasure T) = 0 := by
    have E := W.forced_integral hL hT cf ft cy (Or.inl rfl) H
    refine Eq.trans (integral_congr_ae ?_) E
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure T), Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)]
      with t hu hq
    change (0:KdVForcing L T) t = 0 at hq
    change (0:IntervalL2 T) t = 0 at hu
    simp only [AdjointKernel.load,hu,hq,inner_zero_right,zero_mul,mul_zero,add_zero,zero_add,A,B]
  have dw : HasIntervalWeakDeriv T A B := by
    intro f
    have ef := J f f.contDiff (test_iterate_boundary f 0).2.1
    rw [integral_add (f := fun t => deriv f t*A t) (g := fun t => f t*B t)
      ((smooth_memLp (testDerivative f)).integrable_mul (continuousOn_interval_memLp ca))
      ((smooth_memLp f).integrable_mul (continuousOn_interval_memLp cb))] at ef
    linarith
  have dA (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt A (B t) t := by
    have hi : IntervalIntegrable B volume 0 t := (cb.mono (by
      rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have cBo := cb.mono Ioo_subset_Icc_self
    have d := intervalIntegral.integral_hasDerivAt_right hi (cBo.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (cBo.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (d.const_add (A 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have e := weakDeriv_trace_fundamental hT ca (continuousOn_interval_memLp cb) dw s hs
    linarith
  let f := fun s : ℝ => T-s
  have df (s : ℝ) : HasDerivAt f (-1) s := by simpa only [f,id_eq] using (hasDerivAt_id s).const_sub T
  have cI : ContinuousOn (fun s => (-1)*A s+f s*B s) (Icc 0 T) :=
    (continuousOn_const.mul ca).add ((continuousOn_const.sub continuousOn_id).mul cb)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => f s * A s) hT.le
    ((continuousOn_const.sub continuousOn_id).mul ca) (fun s hs => (df s).mul (dA s hs))
    (cI.intervalIntegrable_of_Icc hT.le)
  have e := J f (contDiff_const.sub contDiff_id) (sub_self T)
  simp only [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo] at I
  change (∫ t, _ ∂intervalMeasure T) = _ at I
  simp only [(df _).deriv] at e
  rw [e] at I
  simp only [f,sub_self,zero_mul,sub_zero,zero_sub,zero_eq_neg,mul_eq_zero,hT.ne',false_or] at I
  exact I

theorem forcedWeak_zero_initial {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T)) (H : ForcedWeak L T 0 0 y) : y 0 = 0 := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  obtain ⟨R⟩ := shifts_exist hc
  apply R.G_injective hL
  rw [map_zero]
  apply (smoothControls_dense L).eq_of_inner_left ℝ
  rintro z ⟨χ,he⟩
  have hz := Lp.ext (he.trans (smooth_memLp χ).coeFn_toLp.symm)
  change z = testState χ at hz
  subst z
  obtain ⟨W⟩ := adjointKernel_exists hc χ
  rw [W.green_pair hc R,inner_zero_left,real_inner_comm, kernel_trace_zero hL hT cy H W,neg_zero]

theorem forcedWeak_unique_curves {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    {d : NeumannData L T} {q : KdVForcing L T} {y z : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (hy : ForcedWeak L T d q y) (hz : ForcedWeak L T d q z) : EqOn y z (Icc 0 T) := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  have H := forcedWeak_sub_curves hL hT cy cz hy hz
  have h₀ := forcedWeak_zero_initial hc hT (cy.sub cz) H
  exact fun t ht => sub_eq_zero.mp (forcedWeak_zero_unique hc hT (cy.sub cz) h₀ H ht)

end KdV
