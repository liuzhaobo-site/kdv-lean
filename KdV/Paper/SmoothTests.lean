module
public import KdV.Paper.NguyenEndpoints

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace KdV

/-- Linear weak residual at one specified space-time test. -/
def LinearTestAt {L T : ℝ} (d : NeumannData L T) (q : KdVForcing L T)
    (y : ℝ → IntervalL2 L) (φ : SpaceTimeField) : Prop :=
    (∫ x, d.1 x * φ (0,x) ∂intervalMeasure L) +
    (∫ t, d.2 t * dxField L 1 φ t L ∂intervalMeasure T) +
    (∫ t, ∫ x, y t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) +
          q t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) = 0

private theorem linearTestAt_sub {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {d : NeumannData L T} {q : KdVForcing L T} {y z : ℝ → IntervalL2 L}
    (my : MemLp y 2 (intervalMeasure T)) (mz : MemLp z 2 (intervalMeasure T))
    {φ : SpaceTimeField} (hφ : AdjointTest L T φ) (Y : LinearTestAt d q y φ)
    (Z : LinearTestAt d q z φ) : LinearTestAt (0 : NeumannData L T) 0 (y-z) φ := by
  unfold LinearTestAt at Y Z ⊢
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


private theorem zero_testAt_scalar {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} {χ : SmoothInput L} (W : AdjointKernel χ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (H : LinearTestAt (0 : NeumannData L T) 0 y (W.timeTest f)) :
    (∫ t,deriv f t*⟪W.state,y t⟫+f t*⟪testState χ,y t⟫ ∂intervalMeasure T) = 0 := by
  let φ := W.timeTest f
  have h := H
  have i : (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  have b : (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure T)).mono (fun t ht => by simp only [ht,Pi.zero_apply,zero_mul]))
  change (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) +
    (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) + _ = 0 at h
  rw [i,b,zero_add,zero_add] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hti
  change (0 : KdVForcing L T) t = 0 at ht
  rw [←W.probe (y t) (f t) (deriv f t)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxi
  change (0 : IntervalL2 L) x = 0 at hx
  change _ = y t x * _ + (0 : KdVForcing L T) t x*φ (t,x)
  rw [ht,hx,zero_mul,add_zero,W.timeTest_rate hL hT hf (Ioo_subset_Icc_self hti) (Ioo_subset_Icc_self hxi)]

private theorem trace_zero_scalar {T : ℝ} (hT : 0 < T) (A B : ℝ → ℝ)
    (ca : ContinuousOn A (Icc 0 T)) (cb : ContinuousOn B (Icc 0 T))
    (J : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → f T=0 →
      (∫ t, deriv f t*A t + f t*B t ∂intervalMeasure T) = 0) : A 0 = 0 := by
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

private theorem smooth_kernel_unique {L T : ℝ} (hc : Critical L) (hT : 0 < T)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T))
    (J : ∀ (χ : SmoothInput L) (W : AdjointKernel χ) (f : ℝ → ℝ), ContDiff ℝ ∞ f → f T=0 →
      (∫ t,deriv f t*⟪W.state,y t⟫+f t*⟪testState χ,y t⟫ ∂intervalMeasure T)=0) :
    EqOn y 0 (Icc 0 T) := by
  have k : ZeroKernelTests L T y := by
    intro χ W a
    exact (integral_congr_ae (ae_of_all _ (fun t => W.probe (y t) (a t) (deriv a t)))).trans
      (J χ W a a.contDiff (test_iterate_boundary a 0).2.1)
  apply k.zero_trajectory hc hT cy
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
  rw [W.green_pair hc R,inner_zero_left,real_inner_comm, trace_zero_scalar hT _ _ (continuousOn_const.inner cy) (continuousOn_const.inner cy) (J χ W),neg_zero]


/-- Testing a continuous trajectory against globally smooth admissible fields
alone implies all closed-rectangle tests, for arbitrary linear forcing. -/
theorem smooth_tests_imply_forced {L T : ℝ} (hc : Critical L) (ht : T ∈ Ioc 0 1)
    (d : NeumannData L T) (q : KdVForcing L T) {y : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (my : MemLp y 2 (intervalMeasure T))
    (h : ∀ φ, ContDiff ℝ ∞ φ → AdjointTest L T φ → LinearTestAt d q y φ) :
    ForcedWeak L T d q y := by
  let hL := critical_length_pos hc
  obtain ⟨R⟩ := linear_pde_input L hc
  let F := R.response T ht
  let V := F.data d + F.source q
  let z := energyCurve V
  have hz : ForcedWeak L T d q z := ((F.represents d q V).mp rfl).2
  have eqy : EqOn (y-z) 0 (Icc 0 T) := by
    apply smooth_kernel_unique hc ht.1 (cy.sub (energyCurve_continuous _).continuousOn)
    intro χ W f cf ft
    let φ := W.timeTest f
    have cφ : ContDiff ℝ ∞ φ := (cf.comp contDiff_fst).mul (W.sw.comp contDiff_snd)
    have hφ := W.isAdjointTest hL cf ft
    exact zero_testAt_scalar hL ht.1 W f cf
      (linearTestAt_sub hL ht.1 my (profile_memLp ht.1.le _) hφ (h φ cφ hφ) (hz φ hφ))
  intro φ hφ
  specialize hz φ hφ
  refine Eq.trans ?_ hz
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht'
  rw [show y t = z t from sub_eq_zero.mp (eqy (Ioo_subset_Icc_self ht'))]

/-- Unrestricted H¹ slices with the original nonlinear integral identity
tested only against restrictions of globally smooth test functions. -/
def SmoothTestSolution {L T : ℝ} (d : NeumannData L T) (y : ℝ → IntervalL2 L) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ MemLp y 2 (intervalMeasure T) ∧
  ∃ p : ℝ → IntervalL2 L, MemLp p 2 (intervalMeasure T) ∧
    (∀ᵐ t ∂intervalMeasure T, HasIntervalWeakDeriv L (y t) (p t)) ∧
    ∀ φ, ContDiff ℝ ∞ φ → AdjointTest L T φ →
    (∫ x, d.1 x * φ (0,x) ∂intervalMeasure L) +
    (∫ t, d.2 t * dxField L 1 φ t L ∂intervalMeasure T) +
    (∫ t, ∫ x, y t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) -
          y t x * p t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) = 0

/-- The choice between closed-rectangle C³ tests and restrictions of globally
smooth admissible tests does not alter the trajectories in the theorem. -/
theorem smoothTestSolution_iff_nguyen {L T : ℝ} (hc : Critical L) (ht : T ∈ Ioc 0 1)
    {d : NeumannData L T} {y : ℝ → IntervalL2 L} : SmoothTestSolution d y ↔ NguyenSolution d y := by
  refine ⟨?_,?_⟩
  · rintro ⟨cy,hy,g,hg,hw,H⟩
    refine ⟨cy,hy,g,hg,hw,(weakIdentity_iff_forced_of_h1 (critical_length_pos hc) d hy hg hw).mpr ?_⟩
    apply smooth_tests_imply_forced hc ht d _ cy hy
    intro φ cφ hφ
    let hL := critical_length_pos hc
    let P := weakH1Product hL.le hy hg
    have hn : ∀ᵐ t ∂intervalMeasure T, ⇑((-P) t) =ᵐ[intervalMeasure L] fun x => -(y t x*g t x) := by
      filter_upwards [Lp.coeFn_neg P,weakH1Product_ae hL hy hg hw] with t ht he
      change (-P) t = -(P t) at ht
      rw [ht]
      filter_upwards [Lp.coeFn_neg (P t),he] with x hx hp
      rw [hx]; exact congrArg Neg.neg hp
    have e (φ : SpaceTimeField) :
        (∫ t, ∫ x, y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
          + (-P) t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
        (∫ t, ∫ x, y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
          - y t x*g t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hn] with t ht
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]; ring
    unfold LinearTestAt
    rw [e φ]
    exact H φ cφ hφ
  · rintro ⟨cy,hy,g,hg,hw,H⟩
    exact ⟨cy,hy,g,hg,hw,fun φ _ hφ => H φ hφ⟩

end KdV
