module

public import KdV.Control.TranslatedData
public import KdV.Control.TestOperator
public import KdV.Control.TimeDelay

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- Place the paper's smooth Neumann input after time 1/2 in the unit
parameter interval. The test is already zero outside its original support. -/
def motherControl {T : ℝ} (g : SmoothInput T) (t : ℝ) : ℝ := g (t-1/2)

theorem motherControl_smooth {T : ℝ} (g : SmoothInput T) : ContDiff ℝ ∞ (motherControl g) :=
  g.contDiff.comp (contDiff_id.sub contDiff_const)

theorem motherControl_before {T : ℝ} (g : SmoothInput T) {t : ℝ} (ht : t ≤ 1/2) :
    motherControl g t = 0 := by
  change g (t-1/2) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge (sub_nonpos.mpr ht)) (g.tsupport_subset h).1)

theorem motherControl_after {T : ℝ} (g : SmoothInput T) {t : ℝ} (ht : 1/2+T ≤ t) :
    motherControl g t = 0 := by
  change g (t-1/2) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge (show T ≤ t-1/2 by linarith)) (g.tsupport_subset h).2)

private theorem real_l2_square {T : ℝ} (u : IntervalL2 T) {f : ℝ → ℝ}
    (hu : ⇑u =ᵐ[intervalMeasure T] f) : ‖u‖^2 = ∫ t,f t^2 ∂intervalMeasure T := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  simp [ht,pow_two]

/-- The unit-interval L² norm is exactly the original L²(0,T) control norm
for every |s|≤1/4 and T≤1/4, including both endpoints. -/
theorem motherControl_shiftedLp_norm {T : ℝ} (hT : T ≤ 1/4) (g : SmoothInput T)
    {s : ℝ} (hs : |s| ≤ 1/4) :
    ‖shiftedLp (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous s‖ = ‖testState g‖ := by
  let δ := (1/2 : ℝ)-s
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  have S : ∀ t, t∉Ioo 0 (1:ℝ) → g (t-δ)=0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨h0,h1⟩ := g.tsupport_subset h
    apply ht
    dsimp only [δ] at h0 h1
    exact ⟨by linarith,by linarith⟩
  let U := shiftedLp (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous s
  have hu : ⇑U =ᵐ[intervalMeasure 1] fun t => g (t-δ) := by
    filter_upwards [shiftedLp_ae (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous s] with t ht
    change U t = motherControl g (t+s) at ht
    rw [ht,motherControl,show t+s-1/2=t-δ by dsimp [δ]; ring]
  have eq : ‖U‖^2 = ‖testState g‖^2 := by
    rw [real_l2_square U hu,real_l2_square (testState g) (smooth_memLp g).coeFn_toLp]
    change (∫ t in Ioo 0 (1:ℝ), g (t-δ)^2) = ∫ t in Ioo 0 T,g t^2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [S t ht]; norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (g.tsupport_subset h))]; norm_num)]
    exact (measurePreserving_sub_right volume δ).integral_comp (measurableEmbedding_subRight δ) (fun t => g t^2)
  change ‖U‖ = ‖testState g‖
  nlinarith only [eq,norm_nonneg U,norm_nonneg (testState g)]

end KdV
