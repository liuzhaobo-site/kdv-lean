module

public import KdV.Operator.GreenInverse
public import KdV.Spectrum.Direction
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter intervalIntegral
open scoped ContDiff

/-- Distributional first derivative on the open interval, tested against every
real smooth function with compact support inside the interval. -/
def HasIntervalWeakDeriv (L : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ φ : SmoothInput L, (∫ x, deriv φ x * u x ∂intervalMeasure L) =
    -(∫ x, φ x * v x ∂intervalMeasure L)

theorem continuousOn_interval_memLp {L : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) :
    MemLp u 2 (intervalMeasure L) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  apply MemLp.of_bound ((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private theorem test_primitive {L : ℝ} (hL : 0 < L) (g : SmoothInput L)
    (hg : (∫ x in 0..L, g x) = 0) : ∃ φ : SmoothInput L, deriv φ = g := by
  let F := fun t : ℝ => ∫ x in 0..t, g x
  have hD (t : ℝ) : HasDerivAt F (g t) t :=
    integral_hasDerivAt_right (g.contDiff.continuous.intervalIntegrable _ _)
      g.contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter g.contDiff.continuous.continuousAt
  have hd : deriv F = g := funext fun t => (hD t).deriv
  have hc : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hD t).differentiableAt, hd ▸ g.contDiff⟩
  let S := insert (L/2) (tsupport g)
  have hS : IsCompact S := g.hasCompactSupport.insert _
  have hs : S ⊆ Ioo 0 L := by
    rintro t (ht|ht)
    · subst t; exact ⟨by linarith,by linarith⟩
    · exact g.tsupport_subset ht
  obtain ⟨a,ha⟩ := hS.exists_isLeast (insert_nonempty ..)
  obtain ⟨b,hb⟩ := hS.exists_isGreatest (insert_nonempty ..)
  have left {t : ℝ} (ht : t < a) : F t = 0 := by
    calc
      _ = ∫ x in 0..t, (0:ℝ) := integral_congr (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxg =>
          (not_le_of_gt (lt_of_le_of_lt hx.2 (max_lt (hs ha.1).1 ht)))
            (ha.2 (mem_insert_of_mem _ hxg))))
      _ = 0 := by simp
  have right {t : ℝ} (ht : b < t) : F t = 0 := by
    have hi : (∫ x in L..t, g x) = 0 := calc
      _ = ∫ x in L..t, (0:ℝ) := integral_congr (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxg =>
          (not_le_of_gt (lt_of_lt_of_le (lt_min (hs hb.1).2 ht) hx.1))
            (hb.2 (mem_insert_of_mem _ hxg))))
      _ = 0 := by simp
    dsimp [F]
    rw [← integral_add_adjacent_intervals (g.contDiff.continuous.intervalIntegrable 0 L)
      (g.contDiff.continuous.intervalIntegrable L t),hg,hi,zero_add]
  have hsup : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact ⟨le_of_not_gt (fun h => ht (left h)),le_of_not_gt (fun h => ht (right h))⟩
  exact ⟨⟨F,hc,isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsup,
    hsup.trans (fun _ hx => ⟨(hs ha.1).1.trans_le hx.1,hx.2.trans_lt (hs hb.1).2⟩)⟩,hd⟩

/-- Vanishing of the distributional derivative forces an L² function to
be constant almost everywhere on a connected interval. -/
theorem weak_zero_is_constant {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : MemLp u 2 (intervalMeasure L)) (hw : HasIntervalWeakDeriv L u 0) :
    ∃ C : ℝ, u =ᵐ[intervalMeasure L] fun _ => C := by
  obtain ⟨η,hηd,hηc,hηs,hη,_⟩ := Spectrum.normalized_direction hL (v := fun _ => (1:ℝ))
    continuous_const (by simp [hL.ne'])
  let e : SmoothInput L := ⟨η,hηd,hηc,hηs⟩
  have hen : (∫ x, e x ∂intervalMeasure L) = 1 := by
    rw [integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at hη
    change (∫ x in Ioo 0 L, η x) = 1
    simpa only [mul_one] using hη
  let C := ∫ x, e x * u x ∂intervalMeasure L
  refine ⟨C,?_⟩
  have hf (g : SmoothInput L) :
      (∫ x, g x * u x ∂intervalMeasure L) = (∫ x, g x ∂intervalMeasure L) * C := by
    let m := ∫ x, g x ∂intervalMeasure L
    let h : SmoothInput L := g - m • e
    have hh (x : ℝ) : h x = g x - m * e x := rfl
    have hm : (∫ x in 0..L, h x) = 0 := by
      rw [integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
      change (∫ x, h x ∂intervalMeasure L) = 0
      simp only [hh]
      rw [MeasureTheory.integral_sub ((smooth_memLp g).integrable (by norm_num))
        (((smooth_memLp e).integrable (by norm_num)).const_mul m),MeasureTheory.integral_const_mul,hen,mul_one]
      exact sub_self m
    obtain ⟨φ,hφ⟩ := test_primitive hL h hm
    have hW := hw φ
    rw [hφ] at hW
    simp only [Pi.zero_apply,mul_zero,MeasureTheory.integral_zero,neg_zero,hh,sub_mul,mul_assoc] at hW
    rw [MeasureTheory.integral_sub (f := fun x => g x*u x) (g := fun x => m*(e x*u x))
      ((smooth_memLp g).integrable_mul hu)
      (((smooth_memLp e).integrable_mul hu).const_mul m),MeasureTheory.integral_const_mul] at hW
    exact sub_eq_zero.mp hW
  have hloc := ((hu.sub (memLp_const C)).locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)).locallyIntegrableOn (Ioo 0 L)
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hd hc hs
    let G : SmoothInput L := ⟨g,hd,hc,hs⟩
    change (∫ x, g x * (u x - C) ∂intervalMeasure L) = 0
    simp_rw [mul_sub]
    rw [MeasureTheory.integral_sub (f := fun x => g x*u x) (g := fun x => g x*C)
      ((smooth_memLp G).integrable_mul hu)
      (((smooth_memLp G).integrable (by norm_num)).mul_const C),MeasureTheory.integral_mul_const,sub_eq_zero]
    exact hf G)
  filter_upwards [h,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
  exact sub_eq_zero.mp (ht hi)

theorem HasIntervalWeakDeriv.congr_ae {L : ℝ} {u v u' v' : ℝ → ℝ}
    (hw : HasIntervalWeakDeriv L u v) (hu : u =ᵐ[intervalMeasure L] u')
    (hv : v =ᵐ[intervalMeasure L] v') : HasIntervalWeakDeriv L u' v' := by
  intro φ
  calc
    _ = ∫ x, deriv φ x*u x ∂intervalMeasure L := MeasureTheory.integral_congr_ae
      (hu.mono (fun x h => congrArg (fun a => deriv φ x * a) h.symm))
    _ = -(∫ x, φ x*v x ∂intervalMeasure L) := hw φ
    _ = _ := congrArg Neg.neg (MeasureTheory.integral_congr_ae
      (hv.mono (fun x h => congrArg (fun a => φ x * a) h)))

private theorem intervalInt_of_memLp {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : MemLp v 2 (intervalMeasure L)) : IntervalIntegrable v volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
  exact hv.integrable (by norm_num)

def weakPrimitive (c : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := c + ∫ t in 0..x, v t

theorem weakPrimitive_ac {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : MemLp v 2 (intervalMeasure L))
    (c : ℝ) : AbsolutelyContinuousOnInterval (weakPrimitive c v) 0 L :=
  (contDiffOn_const (c := c)).absolutelyContinuousOnInterval.add
    ((intervalInt_of_memLp hL hv).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))

theorem weakPrimitive_hasWeakDeriv {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : MemLp v 2 (intervalMeasure L))
    (c : ℝ) : HasIntervalWeakDeriv L (weakPrimitive c v) v := by
  intro φ
  have hφ : AbsolutelyContinuousOnInterval (⇑φ) 0 L :=
    (φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨hl,hr,_⟩ := test_iterate_boundary φ 0
  change φ 0 = 0 at hl
  change φ L = 0 at hr
  have J := (weakPrimitive_ac hL hv c).integral_mul_deriv_eq_deriv_mul hφ
  simp only [hl,hr,mul_zero,sub_zero,zero_sub] at J
  rw [integral_of_le hL.le,integral_Ioc_eq_integral_Ioo,integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at J
  convert J using 1
  · exact MeasureTheory.integral_congr_ae (ae_of_all _ (fun _ => mul_comm ..))
  · congr 1
    apply MeasureTheory.integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(intervalInt_of_memLp hL hv).ae_hasDerivAt_integral] with x hx hi
    have h := ((hx (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hi) 0 (by simp)).const_add c).deriv
    change deriv (weakPrimitive c v) x = v x at h
    rw [h,mul_comm]

/-- One-dimensional Sobolev fundamental theorem: an L² function has weak
derivative v iff it agrees a.e. with a constant plus the primitive of v. -/
theorem weakDeriv_iff_primitive {L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (intervalMeasure L)) (hv : MemLp v 2 (intervalMeasure L)) :
    HasIntervalWeakDeriv L u v ↔ ∃ c : ℝ, u =ᵐ[intervalMeasure L] weakPrimitive c v := by
  constructor
  · intro hw
    let F := weakPrimitive 0 v
    have hc : ContinuousOn F (Icc 0 L) := by
      simpa only [uIcc_of_le hL.le] using (weakPrimitive_ac hL hv 0).continuousOn
    have hp := continuousOn_interval_memLp hc
    have hF : HasIntervalWeakDeriv L F v := weakPrimitive_hasWeakDeriv hL hv 0
    obtain ⟨c,he⟩ := weak_zero_is_constant hL (hu.sub hp) (by
      intro φ
      change (∫ x, deriv φ x * (u x - F x) ∂intervalMeasure L) = _
      simp only [mul_sub,Pi.zero_apply,mul_zero,MeasureTheory.integral_zero,neg_zero]
      rw [MeasureTheory.integral_sub (f := fun x => deriv φ x*u x) (g := fun x => deriv φ x*F x)
        ((smooth_memLp (testDerivative φ)).integrable_mul hu)
        ((smooth_memLp (testDerivative φ)).integrable_mul hp),hw φ,hF φ,sub_self])
    refine ⟨c,?_⟩
    filter_upwards [he] with x hx
    change u x - (0 + ∫ t in 0..x, v t) = c at hx
    change u x = c + ∫ t in 0..x, v t
    linarith
  · rintro ⟨c,hc⟩
    exact (weakPrimitive_hasWeakDeriv hL hv c).congr_ae hc.symm (ae_eq_refl v)

end KdV
