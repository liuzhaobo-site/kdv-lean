module

public import KdV.Operator.RealInverse
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace

/-- The AC representatives of a graph pair yield the exact boundary dissipation. -/
theorem operator_energy {L : ℝ} (hc : Critical L) {x f : IntervalL2 L} (H : OperatorGraph L x f) :
    ⟪f,x⟫ = (greenP L (greenParameter L f) f 0)^2/2 := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  obtain ⟨x',hx',hxv⟩ := operatorGraph_green hL (critical_cos_ne_one hc) f
  have he := operatorGraph_inverse_unique hc H hx'
  subst x'
  let A := greenParameter L f
  let v := greenV L A f
  let p := greenP L A f
  let q := greenQ L A f
  have hIf : IntervalIntegrable (⇑f) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp f).integrable (by norm_num)
  obtain ⟨hv,hp,hq⟩ := ac_green hIf A
  let e := fun t => (v t * v t)*(1/2) + q t*v t - (p t*p t)*(1/2)
  have hhalf : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1/2 : ℝ)) 0 L :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have heac : AbsolutelyContinuousOnInterval e 0 L :=
    (((hv.fun_mul hv).fun_mul hhalf).add (hq.fun_mul hv)).sub ((hp.fun_mul hp).fun_mul hhalf)
  have hd : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt e (f t*v t) t := by
    filter_upwards [ae_green hIf A] with t ht hi
    rcases ht hi with ⟨dv,dp,dq⟩
    change HasDerivAt v (p t) t at dv
    change HasDerivAt p (q t) t at dp
    change HasDerivAt q (f t-p t) t at dq
    convert ((((dv.mul dv).mul_const (1/2)).add (dq.mul dv)).sub ((dp.mul dp).mul_const (1/2))) using 1
    ring
  obtain ⟨hv0,hvL,hpL⟩ := green_boundary (critical_cos_ne_one hc) f
  have ee := ac_primitive hL.le heac hd (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
  change v 0 = 0 at hv0
  change v L = 0 at hvL
  change p L = 0 at hpL
  simp only [e, hv0,hvL,hpL,zero_mul,mul_zero,add_zero,zero_sub] at ee
  rw [L2.inner_def]
  calc
    _ = ∫ t in 0..L, f t * v t := by
      rw [integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hxv] with t ht
      simp only [ht,Real.inner_apply]
      rfl
    _ = _ := by change _ = (p 0)^2/2; linarith only [ee, show (p 0)^2 = p 0 * p 0 by ring]

/-- The real graph is accretive and I+rA is onto for every strictly positive shift. -/
theorem operator_maximal_accretive {L : ℝ} (hc : Critical L) :
    (∀ {x y f g : IntervalL2 L}, OperatorGraph L x f → OperatorGraph L y g →
      0 ≤ ⟪f-g,x-y⟫) ∧
    (∀ r : ℝ, 0 < r → ∀ b : IntervalL2 L, ∃ x f, OperatorGraph L x f ∧ b = x+r • f) := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
  have hpos {x f : IntervalL2 L} (H : OperatorGraph L x f) : 0 ≤ ⟪f,x⟫ := by
    rw [operator_energy hc H]; positivity
  constructor
  · intro x y f g hx hy
    apply hpos
    simpa [sub_eq_add_neg] using operatorGraph_combine hL hx hy 1 (-1)
  · intro r hr b
    obtain ⟨G,hG⟩ := real_green_inverse hc
    let U : IntervalL2 L →L[ℝ] IntervalL2 L := G + r • ContinuousLinearMap.id ℝ _
    let B : IntervalL2 L →L[ℝ] IntervalL2 L →L[ℝ] ℝ := (innerSL ℝ).comp U
    have hB : IsCoercive B := by
      refine ⟨r, hr, ?_⟩
      intro y
      change r*‖y‖*‖y‖ ≤ ⟪G y + r • y,y⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h := hpos ((hG (G y) y).mpr rfl)
      rw [real_inner_comm (G y) y] at h
      nlinarith only [h]
    obtain ⟨f,hf⟩ := hB.continuousLinearEquivOfBilin.surjective b
    refine ⟨G f,f,(hG _ _).mpr rfl,?_⟩
    have huf : U f = hB.continuousLinearEquivOfBilin f :=
      hB.unique_continuousLinearEquivOfBilin (fun _ => rfl)
    exact hf.symm.trans huf.symm

end KdV
