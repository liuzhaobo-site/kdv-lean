module

public import KdV.Control.YosidaLimit
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KdV

def ShiftFamily.approxOrbit {L : ℝ} (R : ShiftFamily L) (x : IntervalL2 L) (n : ℕ) (t : ℝ) :=
  R.yosidaEvolution ((n:ℝ)+1) t x

theorem ShiftFamily.core_uniform_cauchy {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (_hT : 0 ≤ T) (f : IntervalL2 L) : UniformCauchySeqOn (R.approxOrbit (R.G f)) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  let C := 32*‖f‖^2*T
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε^2)
  have hn : 0 < (N:ℝ)+1 := by positivity
  have hfrac : C/((N:ℝ)+1) < ε^2 := by
    apply (div_lt_iff₀ hn).mpr
    have := (div_lt_iff₀ (sq_pos_of_pos he)).mp hN
    nlinarith [sq_pos_of_pos he]
  refine ⟨N,?_⟩
  intro m hm n hn' t ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  calc
    _ ≤ 16*((((m:ℝ)+1)⁻¹)+(((n:ℝ)+1)⁻¹))*‖f‖^2*t :=
      R.yosida_comparison hc (by positivity) (by positivity) ht.1 f
    _ ≤ 16*((((N:ℝ)+1)⁻¹)+(((N:ℝ)+1)⁻¹))*‖f‖^2*T := by
      gcongr <;> first | exact ht.1 | exact ht.2
    _ = C/((N:ℝ)+1) := by unfold C; ring
    _ < ε^2 := hfrac

theorem ShiftFamily.approx_lipschitz {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : IntervalL2 L) :
    dist (R.approxOrbit x n t) (R.approxOrbit y n t) ≤ dist x y := by
  unfold approxOrbit
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact R.yosida_contraction hc (by positivity) ht _

theorem ShiftFamily.uniform_cauchy {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) : UniformCauchySeqOn (R.approxOrbit x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  obtain ⟨y,⟨ψ,hψ⟩,hxy⟩ := (smoothControls_dense L).exists_dist_lt x (by linarith : 0 < ε/4)
  have heq : y = testState ψ := MeasureTheory.Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
  have hgraph := test_in_operatorGraph ψ
  have hcore : y = R.G (testState (testKdV ψ)) := heq.trans ((R.graph _ _).mp hgraph)
  have hcy : UniformCauchySeqOn (R.approxOrbit y) atTop (Icc 0 T) := hcore ▸ R.core_uniform_cauchy hc hT _
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcy (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro m hm n hn t ht
  have h₁ := R.approx_lipschitz hc m ht.1 x y
  have h₂ := R.approx_lipschitz hc n ht.1 y x
  rw [dist_comm y x] at h₂
  exact (dist_triangle4 _ (R.approxOrbit y m t) (R.approxOrbit y n t) _).trans_lt (by
    linarith [hN m hm n hn t ht])

/-- Strong limit of the Yosida evolutions of the differential operator. -/
def ShiftFamily.homogeneous {L : ℝ} (R : ShiftFamily L) (t : ℝ) (x : IntervalL2 L) :=
  limUnder atTop (fun n => R.approxOrbit x n t)

theorem ShiftFamily.homogeneous_uniform {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) :
    TendstoUniformlyOn (R.approxOrbit x) (fun t => R.homogeneous t x) atTop (Icc 0 T) := by
  have H := R.uniform_cauchy hc hT x
  exact H.tendstoUniformlyOn_of_tendsto fun _ ht => (H.cauchySeq ht).tendsto_limUnder

theorem ShiftFamily.homogeneous_continuous {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) : ContinuousOn (fun t => R.homogeneous t x) (Icc 0 T) :=
  (R.homogeneous_uniform hc hT x).continuousOn (Frequently.of_forall fun n t _ =>
    (R.yosida_deriv ((n:ℝ)+1) t x).continuousAt.continuousWithinAt)

theorem ShiftFamily.tendsto_homogeneous {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {t : ℝ} (ht : 0 ≤ t) (x : IntervalL2 L) :
    Tendsto (fun n => R.approxOrbit x n t) atTop (𝓝 (R.homogeneous t x)) :=
  (R.homogeneous_uniform hc ht x).tendsto_at ⟨ht,le_rfl⟩

theorem ShiftFamily.homogeneous_zero {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (x : IntervalL2 L) : R.homogeneous 0 x = x := by
  apply tendsto_nhds_unique (R.tendsto_homogeneous hc le_rfl x)
  simp [approxOrbit,yosidaEvolution]

theorem ShiftFamily.homogeneous_contraction {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {t : ℝ} (ht : 0 ≤ t) (x : IntervalL2 L) : ‖R.homogeneous t x‖ ≤ ‖x‖ :=
  le_of_tendsto (R.tendsto_homogeneous hc ht x).norm (Eventually.of_forall fun n =>
    R.yosida_contraction hc (show 0 < (n:ℝ)+1 by positivity) ht x)

theorem ShiftFamily.homogeneous_add_time {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : IntervalL2 L) :
    R.homogeneous (s+t) x = R.homogeneous s (R.homogeneous t x) := by
  let y := R.homogeneous t x
  have law (n : ℕ) : R.approxOrbit x n (s+t) = R.approxOrbit (R.approxOrbit x n t) n s := by
    unfold approxOrbit yosidaEvolution
    rw [add_smul s t (-R.yosida ((n:ℝ)+1)),NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
    · rfl
    · apply Commute.symm
      change t • (-R.yosida _) * (s • (-R.yosida _)) = s • (-R.yosida _) * (t • (-R.yosida _))
      apply ContinuousLinearMap.ext
      intro u
      simp [smul_smul,mul_comm]
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (IntervalL2 L →L[ℝ] IntervalL2 L)]
      exact edist_lt_top _ _
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (IntervalL2 L →L[ℝ] IntervalL2 L)]
      exact edist_lt_top _ _
  apply tendsto_nhds_unique (R.tendsto_homogeneous hc (add_nonneg hs ht) x)
  apply (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  have h₁ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hc ht x) (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hc hs y) (ε/2) (half_pos hε)
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [law]
  have h := R.approx_lipschitz hc n hs (R.approxOrbit x n t) y
  change dist (R.approxOrbit x n t) y < ε/2 at h₁
  exact (dist_triangle _ (R.approxOrbit y n s) _).trans_lt (by linarith)

def ShiftFamily.solutionOperator {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {t : ℝ} (ht : 0 ≤ t) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := R.homogeneous t
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (R.tendsto_homogeneous hc ht (x+y))
        simpa [approxOrbit] using (R.tendsto_homogeneous hc ht x).add (R.tendsto_homogeneous hc ht y)
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (R.tendsto_homogeneous hc ht (c • x))
        simpa [approxOrbit] using (R.tendsto_homogeneous hc ht x).const_smul c }
    1 (fun x => (R.homogeneous_contraction hc ht x).trans_eq (one_mul _).symm)

end KdV
