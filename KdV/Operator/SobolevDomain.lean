module

public import KdV.Operator.WeakDerivative

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- Interval W^{3,2} specified by distributional derivatives of orders 1, 2
and 3, each represented by a real L² function on the open interval. -/
def HasH3WeakJet (L : ℝ) (v p q d : ℝ → ℝ) : Prop :=
  MemLp v 2 (intervalMeasure L) ∧ MemLp p 2 (intervalMeasure L) ∧
  MemLp q 2 (intervalMeasure L) ∧ MemLp d 2 (intervalMeasure L) ∧
  HasIntervalWeakDeriv L v p ∧ HasIntervalWeakDeriv L p q ∧ HasIntervalWeakDeriv L q d

/-- The KdV graph in distributional Sobolev coordinates. The continuous
representatives of v,v' supply their ordinary one-dimensional boundary traces. -/
def SobolevKdVGraph (L : ℝ) (x f : IntervalL2 L) : Prop :=
  ∃ v p q d : ℝ → ℝ, HasH3WeakJet L v p q d ∧
    ⇑x =ᵐ[intervalMeasure L] v ∧ (∀ᵐ t ∂intervalMeasure L, f t = p t + d t) ∧
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn p (Icc 0 L) ∧
    v 0 = 0 ∧ v L = 0 ∧ p L = 0

theorem HasIntervalWeakDeriv.unique {L : ℝ} {u v w : ℝ → ℝ}
    (hv : MemLp v 2 (intervalMeasure L)) (hw : MemLp w 2 (intervalMeasure L))
    (dv : HasIntervalWeakDeriv L u v) (dw : HasIntervalWeakDeriv L u w) :
    v =ᵐ[intervalMeasure L] w := by
  have hloc := ((hv.sub hw).locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)).locallyIntegrableOn (Ioo 0 L)
  have H := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hg hc hs
    let G : SmoothInput L := ⟨g,hg,hc,hs⟩
    change (∫ x, g x*(v x-w x) ∂intervalMeasure L) = 0
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => g x*v x) (g := fun x => g x*w x)
      ((smooth_memLp G).integrable_mul hv) ((smooth_memLp G).integrable_mul hw),sub_eq_zero]
    exact neg_injective ((dv G).symm.trans (dw G)))
  filter_upwards [H,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  exact sub_eq_zero.mp (hx hi)

theorem interval_trace_unique {L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (h : u =ᵐ[intervalMeasure L] v) (hu : ContinuousOn u (Icc 0 L))
    (hv : ContinuousOn v (Icc 0 L)) : EqOn u v (Icc 0 L) := by
  apply (Measure.eqOn_Ioo_of_ae_eq volume h (hu.mono Ioo_subset_Icc_self)
    (hv.mono Ioo_subset_Icc_self)).of_subset_closure hu hv Ioo_subset_Icc_self
  rw [closure_Ioo hL.ne]

private theorem deriv_of_primitive_identity {L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (intervalMeasure L)) (hv : MemLp v 2 (intervalMeasure L))
    (H : ∀ t ∈ Icc 0 L, u t - u 0 = ∫ x in 0..t, v x) : HasIntervalWeakDeriv L u v := by
  apply (weakDeriv_iff_primitive hL hu hv).mpr
  refine ⟨u 0,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  change u t = u 0 + ∫ x in 0..t, v x
  linarith [H t (Ioo_subset_Icc_self ht)]

theorem weakDeriv_trace_fundamental {L : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 L)) (hv : MemLp v 2 (intervalMeasure L))
    (hw : HasIntervalWeakDeriv L u v) (t : ℝ) (ht : t ∈ Icc 0 L) :
    u t - u 0 = ∫ x in 0..t, v x := by
  obtain ⟨c,he⟩ := (weakDeriv_iff_primitive hL (continuousOn_interval_memLp hu) hv).mp hw
  have hc : ContinuousOn (weakPrimitive c v) (Icc 0 L) := by
    simpa only [uIcc_of_le hL.le] using (weakPrimitive_ac hL hv c).continuousOn
  have H := interval_trace_unique hL he hu hc
  rw [H ht,H (left_mem_Icc.mpr hL.le)]
  simp [weakPrimitive]

private theorem equal_primitives {L t : ℝ} (ht : t ∈ Icc 0 L) {u v : ℝ → ℝ}
    (h : u =ᵐ[intervalMeasure L] v) : (∫ x in 0..t, u x) = ∫ x in 0..t, v x := by
  simp only [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) h)

/-- The traces required in the Sobolev graph always exist: before imposing any
boundary conditions, all three lower-order weak derivatives have AC representatives. -/
theorem HasH3WeakJet.representatives {L : ℝ} (hL : 0 < L) {v p q d : ℝ → ℝ}
    (H : HasH3WeakJet L v p q d) :
    ∃ V P Q : ℝ → ℝ, v =ᵐ[intervalMeasure L] V ∧ p =ᵐ[intervalMeasure L] P ∧
      q =ᵐ[intervalMeasure L] Q ∧ AbsolutelyContinuousOnInterval V 0 L ∧
      AbsolutelyContinuousOnInterval P 0 L ∧ AbsolutelyContinuousOnInterval Q 0 L ∧
      ∀ b ∈ Icc 0 L, V b - V 0 = ∫ t in 0..b, P t ∧
        P b - P 0 = ∫ t in 0..b, Q t ∧ Q b - Q 0 = ∫ t in 0..b, d t := by
  obtain ⟨mv,mp,mq,md,dv,dp,dq⟩ := H
  obtain ⟨a,ha⟩ := (weakDeriv_iff_primitive hL mv mp).mp dv
  obtain ⟨b,hb⟩ := (weakDeriv_iff_primitive hL mp mq).mp dp
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL mq md).mp dq
  refine ⟨_,_,_,ha,hb,hc,weakPrimitive_ac hL mp a,weakPrimitive_ac hL mq b,
    weakPrimitive_ac hL md c,?_⟩
  intro t ht
  simp only [weakPrimitive,intervalIntegral.integral_same,add_zero,add_sub_cancel_left]
  exact ⟨equal_primitives ht hb,equal_primitives ht hc,trivial⟩

/-- On every positive bounded interval the integral graph agrees exactly
with H³, the three boundary traces and f=v'+v'''. -/
theorem operatorGraph_iff_sobolev {L : ℝ} (hL : 0 < L) (x f : IntervalL2 L) :
    OperatorGraph L x f ↔ SobolevKdVGraph L x f := by
  constructor
  · rintro ⟨v,p,q,d,hd,hx,hf,h0,h1,h2,H⟩
    have hdI : IntegrableOn d (Icc 0 L) :=
      (integrableOn_Icc_iff_integrableOn_Ioo (f := d) (μ := volume)).mpr (hd.integrable (by norm_num))
    have hq := operator_primitive_cont hL.le hdI (fun t ht => (H t ht).2.2)
    have hp := operator_primitive_cont hL.le (hq.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).2.1)
    have hv := operator_primitive_cont hL.le (hp.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).1)
    have mv := continuousOn_interval_memLp hv
    have mp := continuousOn_interval_memLp hp
    have mq := continuousOn_interval_memLp hq
    exact ⟨v,p,q,d,⟨mv,mp,mq,hd,deriv_of_primitive_identity hL mv mp (fun t ht => (H t ht).1),
      deriv_of_primitive_identity hL mp mq (fun t ht => (H t ht).2.1),
      deriv_of_primitive_identity hL mq hd (fun t ht => (H t ht).2.2)⟩,hx,hf,hv,hp,h0,h1,h2⟩
  · rintro ⟨v,p,q,d,⟨_,mp,mq,hd,dv,dp,dq⟩,hx,hf,hv,hp,h0,h1,h2⟩
    obtain ⟨c,hq⟩ := (weakDeriv_iff_primitive hL mq hd).mp dq
    refine ⟨v,p,weakPrimitive c d,d,hd,hx,hf,h0,h1,h2,?_⟩
    intro t ht
    refine ⟨weakDeriv_trace_fundamental hL hv mp dv t ht,
      (weakDeriv_trace_fundamental hL hp mq dp t ht).trans (equal_primitives ht hq),?_⟩
    simp [weakPrimitive]

end KdV
