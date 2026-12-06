module

public import KdV.Operator.GreenBound
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set intervalIntegral

private theorem graph_subinterval {L : ℝ} (hL : 0 < L) {p q d : ℝ → ℝ}
    (hd : MemLp d 2 (intervalMeasure L))
    (H : ∀ t ∈ Icc 0 L, (p t - p 0 = ∫ s in 0..t, q s) ∧
      (q t - q 0 = ∫ s in 0..t, d s)) {b : ℝ} (hb : b ∈ Icc 0 L) :
    IntervalIntegrable p volume 0 b ∧ IntervalIntegrable q volume 0 b ∧ IntervalIntegrable d volume 0 b := by
  have hdI : IntegrableOn d (Icc 0 L) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := d) (μ := volume)).mpr (hd.integrable (by norm_num))
  have hq := operator_primitive_cont hL.le hdI (fun t ht => (H t ht).2)
  have hp := operator_primitive_cont hL.le (hq.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).1)
  have hi : uIcc 0 b ⊆ Icc 0 L := by rw [uIcc_of_le hb.1]; exact Icc_subset_Icc_right hb.2
  exact ⟨(hp.mono hi).intervalIntegrable,(hq.mono hi).intervalIntegrable,(hdI.mono_set hi).intervalIntegrable⟩

private theorem combine_ae {L : ℝ} (s t : ℝ) (x y : IntervalL2 L) :
    ⇑(s • x + t • y) =ᵐ[intervalMeasure L] fun r => s*x r+t*y r :=
  (Lp.coeFn_add ..).trans ((Lp.coeFn_smul s x).add (Lp.coeFn_smul t y))

private theorem combine_integrals {b a c : ℝ} {X Y x y : ℝ → ℝ}
    (hx : X b - X 0 = ∫ s in 0..b, x s) (hy : Y b - Y 0 = ∫ s in 0..b, y s)
    (hi : IntervalIntegrable x volume 0 b) (hj : IntervalIntegrable y volume 0 b) :
    (a*X b+c*Y b) - (a*X 0+c*Y 0) = ∫ s in 0..b, a*x s+c*y s := by
  rw [integral_add (hi.const_mul a) (hj.const_mul c), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,← hx,← hy]
  ring

theorem operatorGraph_combine {L : ℝ} (hL : 0 < L) {x f y g : IntervalL2 L}
    (hx : OperatorGraph L x f) (hy : OperatorGraph L y g) (a c : ℝ) :
    OperatorGraph L (a • x + c • y) (a • f + c • g) := by
  obtain ⟨v,p,q,d,hd,hx,hf,hv0,hvL,hpL,H⟩ := hx
  obtain ⟨w,P,Q,D,hD,hy,hg,hw0,hwL,hPL,G⟩ := hy
  refine ⟨fun r => a*v r+c*w r,fun r => a*p r+c*P r,fun r => a*q r+c*Q r,
    fun r => a*d r+c*D r,(hd.const_mul a).add (hD.const_mul c),?_,?_,
    by simp [hv0,hw0],by simp [hvL,hwL],by simp [hpL,hPL],?_⟩
  · filter_upwards [combine_ae a c x y,hx,hy] with r hr ha hb
    simp only [hr,ha,hb]
  · filter_upwards [combine_ae a c f g,hf,hg] with r hr ha hb
    rw [hr,ha,hb]; ring
  · intro r hr
    obtain ⟨ip,iq,id'⟩ := graph_subinterval hL hd (fun s hs => (H s hs).2) hr
    obtain ⟨iP,iQ,iD⟩ := graph_subinterval hL hD (fun s hs => (G s hs).2) hr
    exact ⟨combine_integrals (H r hr).1 (G r hr).1 ip iP,
      combine_integrals (H r hr).2.1 (G r hr).2.1 iq iQ,
      combine_integrals (H r hr).2.2 (G r hr).2.2 id' iD⟩

theorem operatorGraph_inverse_unique {L : ℝ} (hcrit : Critical L) {x y f : IntervalL2 L}
    (hx : OperatorGraph L x f) (hy : OperatorGraph L y f) : x = y := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hcrit; exact Spectrum.length_pos hk
  have h : OperatorGraph L (x-y) 0 := by
    simpa [sub_eq_add_neg] using operatorGraph_combine hL hx hy 1 (-1)
  exact sub_eq_zero.mp (operatorGraph_zero_kernel hcrit h)

/-- On the real graph the inverse relation is precisely the graph of a bounded
linear map on the whole interval L² space. -/
theorem real_green_inverse {L : ℝ} (hcrit : Critical L) :
    ∃ G : IntervalL2 L →L[ℝ] IntervalL2 L,
      ∀ x f, OperatorGraph L x f ↔ x = G f := by
  have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hcrit; exact Spectrum.length_pos hk
  obtain ⟨C,hC,H⟩ := bounded_green_right_inverse hL (critical_cos_ne_one hcrit)
  choose G hG _ bound using H
  let lin : IntervalL2 L →ₗ[ℝ] IntervalL2 L :=
    { toFun := G
      map_add' := fun f g => operatorGraph_inverse_unique hcrit (hG (f+g))
        (by simpa using operatorGraph_combine hL (hG f) (hG g) 1 1)
      map_smul' := fun a f => operatorGraph_inverse_unique hcrit (hG (a • f))
        (by simpa using operatorGraph_combine hL (hG f) (hG f) a 0) }
  refine ⟨lin.mkContinuous C bound,?_⟩
  intro x f
  exact ⟨fun hx => operatorGraph_inverse_unique hcrit hx (hG f),fun hx => hx ▸ hG f⟩

end KdV
