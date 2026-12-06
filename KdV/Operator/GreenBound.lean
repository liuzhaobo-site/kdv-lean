module

public import KdV.Operator.GreenInverse

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set Real intervalIntegral
open scoped RealInnerProductSpace

private theorem greenL1 {L : ℝ} (hL : 0 < L) (f : IntervalL2 L) :
    (∫ t in 0..L, |f t|) ≤ ‖((memLp_const (μ := intervalMeasure L) (1 : ℝ)).toLp : IntervalL2 L)‖ * ‖f‖ := by
  let one : IntervalL2 L := (memLp_const (μ := intervalMeasure L) (1 : ℝ)).toLp
  let F : IntervalL2 L := (Lp.memLp f).norm.toLp
  have hone : ⇑one =ᵐ[intervalMeasure L] (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
  have hF : ⇑F =ᵐ[intervalMeasure L] (fun x => ‖f x‖) := MemLp.coeFn_toLp _
  have hFn : ‖F‖ ≤ ‖f‖ := Lp.norm_le_norm_of_ae_le (hF.mono fun x hx => by rw [hx,norm_norm])
  have hi : ⟪one,F⟫ = ∫ t in 0..L, |f t| := by
    rw [L2.inner_def, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hone,hF] with x ha hb
    simp [ha,hb,Real.norm_eq_abs]
  rw [← hi]
  exact (real_inner_le_norm one F).trans (mul_le_mul_of_nonneg_left hFn (norm_nonneg one))

private theorem partial_bound {L x : ℝ} (hx : x ∈ Icc 0 L) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 L) (hg : ∀ t, |g t| ≤ |f t|) :
    |∫ t in L..x, g t| ≤ ∫ t in 0..L, |f t| := by
  rw [integral_symm, abs_neg]
  have hsub : uIcc x L ⊆ uIcc 0 L := by
    rw [uIcc_of_le hx.2,uIcc_of_le (hx.1.trans hx.2)]; exact Icc_subset_Icc_left hx.1
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f := g) hx.2
    (.of_forall fun t _ => hg t) (hf.abs.mono_set hsub)
  exact hi.trans (integral_mono_interval hx.1 hx.2 le_rfl (.of_forall fun _ => abs_nonneg _) hf.abs)

private theorem greenV_bound {L x : ℝ} (hx : x ∈ Icc 0 L) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 L) (A : ℝ) :
    |greenV L A f x| ≤ 2*|A|+3*(∫ t in 0..L, |f t|) := by
  let M := ∫ t in 0..L, |f t|
  have hb (a b : ℝ) (h : |b| ≤ 1) : |a*b| ≤ |a| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h (abs_nonneg a)).trans_eq (mul_one _)
  have hC : |greenC L f x| ≤ M := partial_bound hx hf fun t => hb _ _ (abs_cos_le_one t)
  have hS : |greenS L f x| ≤ M := partial_bound hx hf fun t => hb _ _ (abs_sin_le_one t)
  have hc : |cos x * greenC L f x| ≤ M := by rw [mul_comm]; exact (hb _ _ (abs_cos_le_one x)).trans hC
  have hs : |sin x * greenS L f x| ≤ M := by rw [mul_comm]; exact (hb _ _ (abs_sin_le_one x)).trans hS
  have ha := hb A (cos (x-L)) (abs_cos_le_one _)
  have hq : |greenQ L A f x| ≤ |A|+M+M :=
    (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ha hc)) hs)
  have h0 : |∫ t in L..x, f t| ≤ M := partial_bound hx hf fun _ => le_rfl
  have h := (abs_sub (A + ∫ t in L..x, f t) (greenQ L A f x)).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl h0)) hq)
  change |A + _ - greenQ L A f x| ≤ 2*|A| + 3*M
  linarith only [h]

theorem green_pointwise_bound {L : ℝ} (hL : 0 < L) (hn : cos L ≠ 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |greenV L (greenParameter L f) f x| ≤ (6/(1-cos L)+3)*(∫ t in 0..L, |f t|) := by
  have hd : 0 < 1 - cos L := sub_pos.mpr (lt_of_le_of_ne (cos_le_one _) hn)
  have h0 := greenV_bound (f := f) (x := 0) (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩) hf 0
  simp only [abs_zero, mul_zero, zero_add] at h0
  have ha : |greenParameter L f| ≤ 3*(∫ t in 0..L, |f t|)/(1-cos L) := by
    rw [greenParameter, abs_div, abs_neg, abs_of_pos hd]
    exact div_le_div_of_nonneg_right h0 hd.le
  have h := greenV_bound hx hf (greenParameter L f)
  calc
    _ ≤ 2*|greenParameter L f| + 3*(∫ t in 0..L, |f t|) := h
    _ ≤ 2*(3*(∫ t in 0..L, |f t|)/(1-cos L)) + 3*(∫ t in 0..L, |f t|) := by gcongr
    _ = _ := by ring

/-- The explicit real graph right inverse is uniformly bounded on the whole L² space. -/
theorem bounded_green_right_inverse {L : ℝ} (hL : 0 < L) (hn : cos L ≠ 1) :
    ∃ C > 0, ∀ f : IntervalL2 L, ∃ x : IntervalL2 L, OperatorGraph L x f ∧
      ⇑x =ᵐ[intervalMeasure L] greenV L (greenParameter L f) f ∧ ‖x‖ ≤ C*‖f‖ := by
  let one : IntervalL2 L := (memLp_const (μ := intervalMeasure L) (1 : ℝ)).toLp
  have hone : ⇑one =ᵐ[intervalMeasure L] (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
  let B := 6/(1-cos L)+3
  have hd : 0 < 1-cos L := sub_pos.mpr (lt_of_le_of_ne (cos_le_one _) hn)
  have hb : 0 < B := by dsimp [B]; positivity
  refine ⟨1+B*‖one‖^2,by positivity,?_⟩
  intro f
  obtain ⟨x,hg,hx⟩ := operatorGraph_green hL hn f
  refine ⟨x,hg,hx,?_⟩
  have hIf : IntervalIntegrable (⇑f) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp f).integrable (by norm_num)
  have hi : (∫ t in 0..L, |f t|) ≤ ‖one‖*‖f‖ := greenL1 hL f
  have hbound : ∀ᵐ t ∂intervalMeasure L, ‖x t‖ ≤ (B*(‖one‖*‖f‖))*‖one t‖ := by
    filter_upwards [hx,hone,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t he hu ht
    rw [he,hu,norm_one,mul_one,Real.norm_eq_abs]
    exact (green_pointwise_bound hL hn hIf (Ioo_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_left hi hb.le)
  have H := Lp.norm_le_mul_norm_of_ae_le_mul hbound
  nlinarith only [H,norm_nonneg f]

end KdV
