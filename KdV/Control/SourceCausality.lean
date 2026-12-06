module

public import KdV.Control.WeakEnergyUnique
public import KdV.Control.NeumannCausality

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- A source that vanishes on a prefix is invisible to every compactly
time-supported adjoint-kernel test in that open prefix. -/
theorem forcedWeak_prefix_tests {L T r : ℝ} (hL : 0 < L) (hT : 0 < T) (hr : r ≤ T)
    {q : KdVForcing L T} {y : ℝ → IntervalL2 L} (hq : ⇑q =ᵐ[intervalMeasure r] 0)
    (hw : ForcedWeak L T 0 q y) : ZeroKernelTests L r y := by
  intro χ W a
  have outside (t : ℝ) (ht : t ∉ Ioo 0 r) : a t = 0 ∧ deriv a t = 0 := by
    have hn : t ∉ tsupport a := fun h => ht (a.tsupport_subset h)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn⟩
  have haT : a T = 0 := (outside T (fun h => (not_lt_of_ge hr) h.2)).1
  have J := hw (W.timeTest a) (W.isAdjointTest hL a.contDiff haT)
  let φ := W.timeTest a
  change (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L)+
    (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T)+ _ = 0 at J
  have h0 (S : ℝ) (g : ℝ → ℝ) : (∫ x, (0 : IntervalL2 S) x*g x ∂intervalMeasure S) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure S)).mono
      (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  rw [h0,h0,zero_add,zero_add] at J
  let B := fun t => ∫ x, y t x*(deriv a t*W.w x+a t*χ x) ∂intervalMeasure L
  have B0 (t : ℝ) (ht : t ∉ Ioo 0 r) : B t = 0 := by
    simp [B,(outside t ht).1,(outside t ht).2]
  have inTr : (∫ t, B t ∂intervalMeasure r) = ∫ t, B t ∂intervalMeasure T := by
    change (∫ t in Ioo 0 r, B t) = ∫ t in Ioo 0 T, B t
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero B0,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => B0 t (fun h => ht (Ioo_subset_Ioo_right hr h)))]
  refine inTr.trans (Eq.trans (integral_congr_ae ?_) J)
  have hqT : ∀ᵐ t ∂intervalMeasure T, t ∈ Ioo 0 r → q t = 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hq)
  filter_upwards [hqT,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hqt ht
  have hsrc : ∀ᵐ x ∂intervalMeasure L, q t x*φ (t,x) = 0 := by
    by_cases hin : t ∈ Ioo 0 r
    · rw [hqt hin]
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
      exact (congrArg (· * φ (t,x)) hx).trans (zero_mul _)
    · exact ae_of_all _ (fun x => by simp [φ,AdjointKernel.timeTest,(outside t hin).1])
  apply integral_congr_ae
  filter_upwards [hsrc,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxi
  change y t x*(deriv a t*W.w x+a t*χ x) =
    y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)+q t x*φ (t,x)
  rw [hx,add_zero,W.timeTest_rate hL hT a.contDiff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hxi)]

theorem forcedWeak_zero_prefix {L T r : ℝ} (hc : Critical L) (hT : 0 < T) (hr : r ∈ Icc 0 T)
    {q : KdVForcing L T} {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T))
    (h0 : y 0 = 0) (hq : ⇑q =ᵐ[intervalMeasure r] 0) (hw : ForcedWeak L T 0 q y) :
    EqOn y 0 (Icc 0 r) := by
  rcases hr.1.eq_or_lt with he|hp
  · subst r; simpa only [Icc_self,eqOn_singleton,Pi.zero_apply] using h0
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  exact (forcedWeak_prefix_tests hL hT hr.2 hq hw).zero_trajectory hc hp
    (hy.mono (Icc_subset_Icc_right hr.2)) h0

/-- Equality of forcing on the open prefix gives equality of all state values
through its right endpoint and equality of the space-time gradients there a.e. -/
theorem LinearNeumannResponse.source_prefix_eq {L T r : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) (hc : Critical L) (hr : r ∈ Icc 0 T)
    {q p : KdVForcing L T} (hqp : ⇑q =ᵐ[intervalMeasure r] ⇑p) :
    EqOn (flattenProfile hT.le (F.source q).val.1) (flattenProfile hT.le (F.source p).val.1) (Icc 0 r) ∧
    beforeTime r (energyGradient hL.le hT.le (F.source q)) =
      beforeTime r (energyGradient hL.le hT.le (F.source p)) := by
  let Y := F.source (q-p)
  have H := (F.represents 0 (q-p) Y).mp (by simp [Y])
  have hy : ContinuousOn (flattenProfile hT.le Y.val.1) (Icc 0 T) :=
    (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  have hs : ⇑(q-p) =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub q p),hqp] with t ht he
    change (q-p) t = 0
    simpa only [Pi.sub_apply,he,sub_self] using ht
  have hz := forcedWeak_zero_prefix hc hT hr hy H.1 hs H.2
  have hyz : Y = F.source q-F.source p := map_sub .. 
  constructor
  · intro t ht
    have he := hz ht
    rw [hyz] at he
    exact sub_eq_zero.mp he
  have hg : ∀ᵐ t ∂intervalMeasure T, t ∈ Ioo 0 r → Y.val.2 t = 0 := by
    filter_upwards [(energyPair_iff hL.le hT.le Y.val).mp Y.property] with t ht hti
    have he := hz (Ioo_subset_Icc_self hti)
    change flattenProfile hT.le Y.val.1 t = 0 at he
    rw [he] at ht
    exact ht.gradient_unique hL ((dirichletSlice_iff hL.le 0 0).mpr (by simp))
  have htr : beforeTime r (energyGradient hL.le hT.le Y) = 0 := by
    apply Lp.ext
    filter_upwards [beforeTime_ae r (energyGradient hL.le hT.le Y),
      Lp.coeFn_zero (IntervalL2 L) 2 (intervalMeasure T),hg] with t ht hzero hgt
    rw [ht,hzero]
    by_cases hti : t ∈ Ioo 0 r
    · rw [indicator_of_mem hti]; exact hgt hti
    · exact indicator_of_notMem hti _
  rw [hyz,map_sub,sub_eq_add_neg,beforeTime_add,beforeTime_neg,← sub_eq_add_neg,sub_eq_zero] at htr
  exact htr

theorem LinearNeumannResponse.causal_of_critical {L T : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) (hc : Critical L) : F.Causal := by
  intro r hr q
  refine (F.source_prefix_eq (hL := hL) (hT := hT) (q := q) (p := beforeTime r q) hc hr ?_).2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (beforeTime_ae r q),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hti
  exact (ht.trans (indicator_of_mem hti _)).symm

end KdV
