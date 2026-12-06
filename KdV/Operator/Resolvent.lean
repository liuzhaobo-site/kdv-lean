module

public import KdV.Operator.Graph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

namespace KdV
open Set MeasureTheory intervalIntegral Filter

theorem critical_cos_ne_one {L : ℝ} (h : Critical L) : Real.cos L ≠ 1 := by
  obtain ⟨k,l,hk,hl,hc,rfl⟩ := h
  intro he
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp he
  have hpos := Spectrum.length_pos (l := l) hk
  rcases n with n | n
  · apply Spectrum.length_ne_integer_period hc n
    simpa [mul_comm] using hn.symm
  · push_cast at hn
    have hp := Real.pi_pos
    have hx : (-((n:ℝ)+1)) * (2*Real.pi) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
    linarith

theorem operator_primitive_cont {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hI : IntegrableOn g (Icc 0 L))
    (h : ∀ x ∈ Icc 0 L, f x - f 0 = ∫ s in 0..x, g s) : ContinuousOn f (Icc 0 L) := by
  have hi : IntegrableOn g (uIcc 0 L) := by rwa [uIcc_of_le hL]
  have hc := continuousOn_primitive_interval hi
  rw [uIcc_of_le hL] at hc
  exact ((continuousOn_const (c := f 0)).add hc).congr (fun x hx => by dsimp; linarith [h x hx])

private theorem primitive_deriv {L : ℝ} {f g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 L)) (h : ∀ x ∈ Icc 0 L, f x - f 0 = ∫ s in 0..x, g s)
    {x : ℝ} (hx : x ∈ Ioo 0 L) : HasDerivAt f (g x) x := by
  have hc' := hc.mono Ioo_subset_Icc_self
  have hi : IntervalIntegrable g volume 0 x :=
    (hc.mono (show uIcc 0 x ⊆ Icc 0 L by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hp := (integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc' x hx)
    (hc'.continuousAt (isOpen_Ioo.mem_nhds hx))).const_add (f 0)
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  change f y = f 0 + _
  linarith [h y (Ioo_subset_Icc_self hy)]

/-- The homogeneous equation with the two right traces has precisely this profile. -/
theorem homogeneous_terminal_profile {L A : ℝ} {v p : ℝ → ℝ} (hL : 0 ≤ L)
    (hv : ContinuousOn v (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L))
    (hv' : ∀ t ∈ Ioo 0 L, HasDerivAt v (p t) t)
    (hp' : ∀ t ∈ Ioo 0 L, HasDerivAt p (A - v t) t)
    (hvL : v L = 0) (hpL : p L = 0) :
    ∀ x ∈ Icc 0 L, v x = A*(1-Real.cos (x-L)) := by
  let V := fun x => v x - A*(1-Real.cos (x-L))
  let P := fun x => p x - A*Real.sin (x-L)
  let E := fun x => (V x)^2 + (P x)^2
  have vc : ContinuousOn V (Icc 0 L) := hv.sub (show ContinuousOn (fun x : ℝ => A*(1-Real.cos (x-L))) _ by fun_prop)
  have pc : ContinuousOn P (Icc 0 L) := hp.sub (show ContinuousOn (fun x : ℝ => A*Real.sin (x-L)) _ by fun_prop)
  have ec : ContinuousOn E (Icc 0 L) := (vc.pow 2).add (pc.pow 2)
  have hE (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt E 0 t := by
    have dx := (hasDerivAt_id t).sub_const L
    have hV : HasDerivAt V (P t) t := by
      convert (hv' t ht).sub ((dx.cos.const_sub 1).const_mul A) using 1
      · rfl
      · simp [P]
    have hP : HasDerivAt P (-V t) t := by
      convert (hp' t ht).sub (dx.sin.const_mul A) using 1
      · rfl
      · simp [V]; ring
    convert (hV.pow 2).add (hP.pow 2) using 1; ring
  have eL : E L = 0 := by simp [E,V,P,hvL,hpL]
  intro x hx
  have ex : E x = 0 := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · exact eL
    have hi : Ioo x L ⊆ Ioo 0 L := Ioo_subset_Ioo_left hx.1
    obtain ⟨t,ht,H⟩ := exists_deriv_eq_slope E hlt (ec.mono (Icc_subset_Icc_left hx.1))
      (fun t ht => (hE t (hi ht)).differentiableAt.differentiableWithinAt)
    rw [(hE t (hi ht)).deriv, eL] at H
    have hzero := (div_eq_zero_iff.mp H.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  have hz : V x = 0 := by dsimp [E] at ex; nlinarith [sq_nonneg (P x),sq_nonneg (V x)]
  exact sub_eq_zero.mp hz

/-- Injectivity at zero for the actual real absolutely continuous graph with L² forcing. -/
theorem operatorGraph_zero_kernel {L : ℝ} (hcrit : Critical L) {x : IntervalL2 L}
    (hg : OperatorGraph L x 0) : x = 0 := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hcrit; exact Spectrum.length_pos hk
  obtain ⟨v,p,q,d,hd,hx,hf,hv0,hvL,hpL,H⟩ := hg
  have hdI : IntegrableOn d (Icc 0 L) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := d) (μ := volume)).mpr
      (hd.integrable (by norm_num))
  have hcq := operator_primitive_cont hL.le hdI (fun t ht => (H t ht).2.2)
  have hcp := operator_primitive_cont hL.le (hcq.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).2.1)
  have hcv := operator_primitive_cont hL.le (hcp.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).1)
  have hda : d =ᵐ[intervalMeasure L] -p := by
    filter_upwards [hf, Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with t ht hz
    change d t = -(p t)
    simp only [hz, Pi.zero_apply] at ht
    linarith
  have hrel (t : ℝ) (ht : t ∈ Icc 0 L) : q t = q 0 - v t := by
    have ha : d =ᵐ[volume.restrict (Ioo 0 t)] -p :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hda
    have hi : (∫ r in 0..t, d r) = -(∫ r in 0..t, p r) := by
      rw [← intervalIntegral.integral_neg]
      simp only [integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ha
    linarith [(H t ht).2.2, (H t ht).1]
  have hrep := homogeneous_terminal_profile (A := q 0) hL.le hcv hcp
    (fun t ht => primitive_deriv hcp (fun y hy => (H y hy).1) ht)
    (fun t ht => (hrel t (Ioo_subset_Icc_self ht)) ▸
      primitive_deriv hcq (fun y hy => (H y hy).2.1) ht) hvL hpL
  have hinit := hrep 0 ⟨le_rfl,hL.le⟩
  rw [hv0, zero_sub, Real.cos_neg] at hinit
  have hq := (mul_eq_zero.mp hinit.symm).resolve_right (sub_ne_zero.mpr (critical_cos_ne_one hcrit).symm)
  apply Lp.ext
  apply hx.trans
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  simpa [hq] using hrep t (Ioo_subset_Icc_self ht)

end KdV
