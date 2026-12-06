module

public import KdV.Operator.ComplexPowers
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

theorem realPart_inner {L : ℝ} (x y : IntervalCL2 L) :
    (⟪x,y⟫_ℂ).re = ⟪rePart L x,rePart L y⟫_ℝ + ⟪imPart L x,imPart L y⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  change Complex.reCLM (∫ t, ⟪x t,y t⟫_ℂ ∂intervalMeasure L) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) x y),
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [Complex.reCLM.coeFn_compLpL x,Complex.reCLM.coeFn_compLpL y,
    Complex.imCLM.coeFn_compLpL x,Complex.imCLM.coeFn_compLpL y] with t hxr hyr hxi hyi
  change rePart L x t = (x t).re at hxr
  change rePart L y t = (y t).re at hyr
  change imPart L x t = (x t).im at hxi
  change imPart L y t = (y t).im at hyi
  simp [hxr,hyr,hxi,hyi,RCLike.inner_apply,Complex.mul_re]

theorem complex_graph_accretive {L : ℝ} (hc : Critical L) {x f : IntervalCL2 L}
    (H : ComplexOperatorGraph L x f) : 0 ≤ (⟪f,x⟫_ℂ).re := by
  rw [realPart_inner, operator_energy hc H.1, operator_energy hc H.2]
  positivity

private theorem complex_self_smul (z : ℂ) {L : ℝ} (x : IntervalCL2 L) :
    (⟪z • x,x⟫_ℂ).re = z.re * ‖x‖^2 := by
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  norm_cast
  simp [Complex.mul_re, pow_two]

/-- For every complex shift of positive real part, solve (z+A)x=b.
The bound is 1/Re(z) in the complex L² norm. -/
theorem complex_shift_exists {L : ℝ} (hc : Critical L) {z : ℂ} (hz : 0 < z.re)
    (b : IntervalCL2 L) : ∃ x f, ComplexOperatorGraph L x f ∧
      b = z • x + f ∧ ‖x‖ ≤ ‖b‖ / z.re := by
  let _ := InnerProductSpace.rclikeToReal ℂ (IntervalCL2 L)
  obtain ⟨G,hG⟩ := complex_green_inverse hc
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hi : 0 < z⁻¹.re := by rw [Complex.inv_re]; have hq := Complex.normSq_pos.mpr hn; positivity
  let T : IntervalCL2 L →L[ℂ] IntervalCL2 L := G + z⁻¹ • ContinuousLinearMap.id ℂ _
  let B : IntervalCL2 L →L[ℝ] IntervalCL2 L →L[ℝ] ℝ := (innerSL ℝ).comp (T.restrictScalars ℝ)
  have co : IsCoercive B := by
    refine ⟨_,hi,?_⟩
    intro y
    change z⁻¹.re*‖y‖*‖y‖ ≤ (⟪G y + z⁻¹ • y,y⟫_ℂ).re
    rw [inner_add_left, Complex.add_re, complex_self_smul]
    have hp := complex_graph_accretive hc ((hG _ _).mpr rfl : ComplexOperatorGraph L (G y) y)
    have hsym : (⟪G y,y⟫_ℂ).re = (⟪y,G y⟫_ℂ).re := by rw [← inner_conj_symm]; rfl
    rw [hsym]; nlinarith only [hp]
  obtain ⟨f,hf⟩ := co.continuousLinearEquivOfBilin.surjective (z⁻¹ • b)
  have hT : T f = co.continuousLinearEquivOfBilin f :=
    co.unique_continuousLinearEquivOfBilin (fun _ => rfl)
  have he := hT.trans hf
  change G f + z⁻¹ • f = z⁻¹ • b at he
  have he' := congrArg (fun u : IntervalCL2 L => z • u) he
  simp only [smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul] at he'
  refine ⟨G f,f,(hG _ _).mpr rfl,he'.symm,?_⟩
  have hp := complex_graph_accretive hc ((hG _ _).mpr rfl : ComplexOperatorGraph L (G f) f)
  have hh := re_inner_le_norm (𝕜 := ℂ) b (G f)
  rw [← he',inner_add_left] at hh
  change (⟪z • G f,G f⟫_ℂ).re + (⟪f,G f⟫_ℂ).re ≤ _ at hh
  rw [complex_self_smul,he'] at hh
  apply (le_div_iff₀ hz).mpr
  rcases (norm_nonneg (G f)).eq_or_lt with hz' | hpos
  · rw [← hz',zero_mul]; exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hh,hp]

end KdV
