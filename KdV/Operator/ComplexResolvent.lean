module

public import KdV.Operator.ComplexShifts

@[expose] public section
noncomputable section

namespace KdV
open Set MeasureTheory
open scoped InnerProductSpace

theorem ShiftFamily.dense_range_G {L : ℝ} (R : ShiftFamily L) : DenseRange R.G := by
  intro x
  apply closure_mono _ ((smoothControls_dense L) x)
  intro y hy
  obtain ⟨g,hg⟩ := hy
  have hstate : y = testState g := Lp.ext (hg.trans (smooth_memLp g).coeFn_toLp.symm)
  exact ⟨testState (testKdV g), (hstate.trans ((R.graph _ _).mp (test_in_operatorGraph g))).symm⟩

private def pack (L : ℝ) : IntervalL2 L × IntervalL2 L →L[ℝ] IntervalCL2 L :=
  (embedReal L).comp (ContinuousLinearMap.fst ℝ _ _) +
    Complex.I • (embedReal L).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem pack_parts {L : ℝ} (p : IntervalL2 L × IntervalL2 L) :
    rePart L (pack L p) = p.1 ∧ imPart L (pack L p) = p.2 := by
  simp [pack,re_complex_smul,im_complex_smul]

theorem complexGraph_closed_dense {L : ℝ} (hc : Critical L) :
    IsClosed {p : IntervalCL2 L × IntervalCL2 L | ComplexOperatorGraph L p.1 p.2} ∧
      Dense {x : IntervalCL2 L | ∃ y, ComplexOperatorGraph L x y} := by
  obtain ⟨G,hG⟩ := complex_green_inverse hc
  refine ⟨?_,?_⟩
  · simpa only [hG,Function.comp_apply] using (isClosed_eq continuous_fst (G.continuous.comp continuous_snd))
  obtain ⟨R⟩ := shifts_exist hc
  have hpack : Function.Surjective (pack L) := fun x =>
    ⟨(rePart L x,imPart L x),complex_ext (pack_parts _).1 (pack_parts _).2⟩
  have H := hpack.denseRange.comp (R.dense_range_G.prodMap R.dense_range_G) (pack L).continuous
  apply H.mono
  rintro x ⟨⟨a,b⟩,rfl⟩
  refine ⟨pack L (a,b),?_⟩
  change ComplexOperatorGraph L (pack L (R.G a,R.G b)) (pack L (a,b))
  simp only [ComplexOperatorGraph,R.graph,(pack_parts ..).1,(pack_parts ..).2]
  exact ⟨trivial,trivial⟩

theorem complexGraph_singleValued {L : ℝ} (hL : 0 < L) {x f g : IntervalCL2 L}
    (hf : ComplexOperatorGraph L x f) (hg : ComplexOperatorGraph L x g) : f = g :=
  complex_ext (operatorGraph_singleValued hL hf.1 hg.1) (operatorGraph_singleValued hL hf.2 hg.2)

private theorem cx_shift_bound {L : ℝ} (hc : Critical L) {z : ℂ} (hz : 0 < z.re)
    {x f : IntervalCL2 L} (H : ComplexOperatorGraph L x f) :
    ‖x‖ ≤ ‖z • x + f‖ / z.re := by
  apply (le_div_iff₀ hz).mpr
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hx
  have h := re_inner_le_norm (𝕜 := ℂ) (z • x + f) x
  rw [inner_add_left] at h
  have he : (⟪z • x,x⟫_ℂ).re = z.re*‖x‖^2 := by
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]; norm_cast; simp [Complex.mul_re,pow_two]
  change (⟪z • x,x⟫_ℂ).re + (⟪f,x⟫_ℂ).re ≤ _ at h
  rw [he] at h
  nlinarith only [h,complex_graph_accretive hc H]

/-- Graph formulation of the complex right-half-plane resolvent bound.
The sign is z+A, so the corresponding spectral point for A is −z. -/
theorem complex_right_half_plane {L : ℝ} (hc : Critical L) {z : ℂ} (hz : 0 < z.re) :
    ∃ B : IntervalCL2 L →L[ℂ] IntervalCL2 L, ‖B‖ ≤ 1/z.re ∧
      ∀ b x, ComplexOperatorGraph L x (b-z • x) ↔ x = B b := by
  obtain ⟨G,hG⟩ := complex_green_inverse hc
  have unique {x y b : IntervalCL2 L}
      (hx : ComplexOperatorGraph L x (b-z • x)) (hy : ComplexOperatorGraph L y (b-z • y)) : x = y := by
    have hg : ComplexOperatorGraph L (x-y) ((b-z • x)-(b-z • y)) := by
      rw [hG,map_sub,← (hG ..).mp hx,← (hG ..).mp hy]
    have H := cx_shift_bound hc hz hg
    rw [smul_sub,show z • x-z • y+((b-z • x)-(b-z • y)) = 0 by abel,norm_zero,zero_div] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  have hex (b : IntervalCL2 L) : ∃ x, ComplexOperatorGraph L x (b-z • x) ∧ ‖x‖ ≤ (1/z.re)*‖b‖ := by
    obtain ⟨x,f,hg,he,hb⟩ := complex_shift_exists hc hz b
    refine ⟨x,?_,hb.trans_eq (by ring)⟩
    rw [he,add_sub_cancel_left]; exact hg
  choose B hB hnorm using hex
  let U : IntervalCL2 L →ₗ[ℂ] IntervalCL2 L :=
    { toFun := B
      map_add' := fun b c => unique (hB _) (by
        rw [hG,smul_add,show b+c-(z • B b + z • B c)=(b-z • B b)+(c-z • B c) by abel,
          map_add,← (hG ..).mp (hB b),← (hG ..).mp (hB c)])
      map_smul' := fun a b => unique (hB _) (by
        simp only [RingHom.id_apply]
        rw [hG,smul_comm z a (B b),← smul_sub,map_smul,← (hG ..).mp (hB b)]) }
  let V := U.mkContinuous (1/z.re) hnorm
  refine ⟨V,V.opNorm_le_bound (by positivity) hnorm,?_⟩
  intro b x
  exact ⟨fun h => unique h (hB b),fun he => he ▸ hB b⟩

end KdV
