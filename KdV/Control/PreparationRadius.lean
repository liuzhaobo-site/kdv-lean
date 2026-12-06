module
public import KdV.Control.PreparedEnergy
public import KdV.Control.MotherTrajectory

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Topology
namespace KdV

theorem testState_smul {L : ℝ} (ρ : ℝ) (ψ : SmoothInput L) :
    testState (ρ • ψ) = ρ • testState ψ := by
  apply MeasureTheory.Lp.ext
  exact (smooth_memLp (ρ • ψ)).coeFn_toLp.trans
    (((smooth_memLp ψ).coeFn_toLp.symm.const_smul ρ).trans (MeasureTheory.Lp.coeFn_smul ..).symm)

/-- A single positive radius works for the whole ray and all controls, even
when the high Sobolev norms of those controls are unbounded. -/
theorem prepared_mother_radius {L : ℝ} (hL : 0 < L)
    (F : LinearNeumannResponse hL.le (T := 1) (by norm_num)) (ψ : SmoothInput L) (hψ : testState ψ ≠ 0)
    (Q : ℝ → ℝ → IntervalL2 L) (hq : ∀ ρ, Continuous (Q ρ))
    (hq0 : Tendsto (fun ρ => ‖shiftedLp (T := 1) (by norm_num) 1 (Q ρ) (hq ρ) 0‖) (𝓝 0) (𝓝 0)) :
    ∃ R > 0, ∀ T ∈ Ioc (0:ℝ) (1/4), ∀ ρ : ℝ, 0 < ρ → ∀ g : SmoothInput T,
      ‖testState (ρ • ψ)‖+‖testState g‖ < R →
      ‖classicalEnergyPair hL.le (T := 1) (by norm_num) (preparedField ψ ρ) (preparedGrad_cont ψ ρ)‖ ≤ F.solutionRadius ∧
      ‖F.linearInputCLM (motherInput g (Q ρ) (hq ρ) 0)‖ < F.solutionRadius/2 := by
  let C := ‖F.linearInputCLM‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := (F.solutionRadius/2)/C
  have hε : 0 < ε := div_pos (half_pos F.solutionRadius_pos) hC
  have hq' := hq0.eventually_lt_const hε
  obtain ⟨δ,hδ,hgood⟩ := Metric.eventually_nhds_iff.mp ((preparedEnergy_small hL.le ψ F.solutionRadius_pos).and hq')
  have hp := norm_pos_iff.mpr hψ
  refine ⟨min ε (δ*‖testState ψ‖),lt_min hε (mul_pos hδ hp),?_⟩
  intro T hT ρ hρ g hsize
  have hg : ‖testState g‖ < ε := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) (hsize.trans_le (min_le_left ..))
  have hr : ρ < δ := by
    have h := (le_add_of_nonneg_right (norm_nonneg (testState g))).trans_lt (hsize.trans_le (min_le_right ..))
    rw [testState_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at h
    exact lt_of_mul_lt_mul_right h hp.le
  obtain ⟨hew,heq⟩ := hgood (show dist ρ 0 < δ by simpa only [Real.dist_eq,sub_zero,abs_of_pos hρ] using hr)
  refine ⟨hew.le,?_⟩
  let z := motherInput g (Q ρ) (hq ρ) 0
  have hz : ‖z‖ < ε := by
    change ‖(((0,shiftedLp (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous 0),
      shiftedLp (T := 1) (by norm_num) 1 (Q ρ) (hq ρ) 0) : LinearInput L 1)‖ < ε
    simp only [Prod.norm_def,norm_zero,motherControl_shiftedLp_norm hT.2 g (s := 0) (by norm_num)]
    exact max_lt (max_lt hε hg) heq
  calc
    ‖F.linearInputCLM z‖ ≤ ‖F.linearInputCLM‖*‖z‖ := F.linearInputCLM.le_opNorm z
    _ ≤ C*‖z‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
    _ < C*ε := mul_lt_mul_of_pos_left hz hC
    _ = F.solutionRadius/2 := by dsimp only [ε]; field_simp

end KdV
