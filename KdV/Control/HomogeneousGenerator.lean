module

public import KdV.Control.HomogeneousEvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace KdV

theorem ShiftFamily.shift_vanishes {L : ℝ} (R : ShiftFamily L) (x : IntervalL2 L) :
    Tendsto (fun n : ℕ => R.K ((n:ℝ)+1) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,⟨ψ,hψ⟩,hxy⟩ := (smoothControls_dense L).exists_dist_lt x (half_pos he)
  have heq : y = testState ψ := Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
  let a := testState (testKdV ψ)
  have hg : OperatorGraph L y a := heq ▸ test_in_operatorGraph ψ
  obtain ⟨N,hN⟩ := exists_nat_gt (4*‖a‖/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have small : 2*‖a‖/((n:ℝ)+1) < ε/2 := by
    apply (div_lt_iff₀ hpos).mpr
    have hN' := (div_lt_iff₀ he).mp hN
    have hm : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hm he.le]
  rw [dist_zero_right]
  have hd := R.contract hpos (x-y)
  rw [map_sub] at hd
  rw [dist_eq_norm] at hxy
  have H := R.core_bound hg hpos
  have ht := dist_triangle (R.K ((n:ℝ)+1) x) (R.K ((n:ℝ)+1) y) 0
  simp only [dist_eq_norm,sub_zero] at ht
  linarith

/-- On the actual graph, the strong limit solves the integrated homogeneous
equation. Both the spatial domain and the right-hand side are fixed. -/
theorem ShiftFamily.homogeneous_integral {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {t : ℝ} (ht : 0 ≤ t) (f : IntervalL2 L) :
    R.homogeneous t (R.G f) - R.G f = -(∫ τ in (0:ℝ)..t, R.homogeneous τ f) := by
  let V := fun (n : ℕ) τ => R.approxOrbit (R.yosida ((n:ℝ)+1) (R.G f)) n τ
  have hvel (n : ℕ) (τ : ℝ) : HasDerivAt (R.approxOrbit (R.G f) n) (-V n τ) τ := by
    let B := R.yosida ((n:ℝ)+1)
    let S := R.yosidaEvolution ((n:ℝ)+1) τ
    have hd := (hasDerivAt_exp_smul_const (-B) τ).clm_apply (hasDerivAt_const τ (R.G f))
    change HasDerivAt (fun t => R.yosidaEvolution ((n:ℝ)+1) t (R.G f)) (-V n τ) τ
    simpa [V,approxOrbit,yosidaEvolution,B] using hd
  have hV (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr
    (fun τ => (R.yosida_deriv ((n:ℝ)+1) τ _).continuousAt)
  have hft (n : ℕ) : R.approxOrbit (R.G f) n t - R.G f = -(∫ τ in (0:ℝ)..t, V n τ) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun τ _ => hvel n τ) ((hV n).neg.intervalIntegrable _ _)
    simpa [approxOrbit,yosidaEvolution,intervalIntegral.integral_neg] using H.symm
  have hnorm (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : ‖V n τ‖ ≤ 2*‖f‖ := by
    apply (R.yosida_contraction hc (show 0 < (n:ℝ)+1 by positivity) hτ _).trans
    rw [R.yosida_on_domain (by positivity)]
    linarith [norm_sub_le f (R.K ((n:ℝ)+1) f),R.contract (show 0 < (n:ℝ)+1 by positivity) f]
  have hlim {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun n => V n τ) atTop (𝓝 (R.homogeneous τ f)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h₁ := Metric.tendsto_nhds.mp (R.shift_vanishes f) (ε/2) (half_pos he)
    have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hc hτ f) (ε/2) (half_pos he)
    filter_upwards [h₁,h₂] with n h₁ h₂
    have hb := R.approx_lipschitz hc n hτ (R.yosida ((n:ℝ)+1) (R.G f)) f
    have heq : dist (R.yosida ((n:ℝ)+1) (R.G f)) f = ‖R.K ((n:ℝ)+1) f‖ := by
      rw [R.yosida_on_domain (by positivity),dist_eq_norm]; simp
    rw [heq] at hb
    rw [dist_zero_right] at h₁
    change dist (V n τ) (R.approxOrbit f n τ) ≤ _ at hb
    exact (dist_triangle _ (R.approxOrbit f n τ) _).trans_lt (by linarith)
  have hI : Tendsto (fun n => ∫ τ in (0:ℝ)..t, V n τ) atTop (𝓝 (∫ τ in (0:ℝ)..t, R.homogeneous τ f)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 2*‖f‖)
    · exact Eventually.of_forall fun n => (hV n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => hnorm n ((uIoc_of_le ht ▸ hτ).1.le)
    · exact continuous_const.intervalIntegrable _ _
    · exact Eventually.of_forall fun τ hτ => hlim ((uIoc_of_le ht ▸ hτ).1.le)
  apply tendsto_nhds_unique ((R.tendsto_homogeneous hc ht (R.G f)).sub_const (R.G f))
  exact hI.neg.congr (fun n => (hft n).symm)

theorem ShiftFamily.homogeneous_commute {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {t : ℝ} (ht : 0 ≤ t) (f : IntervalL2 L) : R.homogeneous t (R.G f) = R.G (R.homogeneous t f) := by
  apply tendsto_nhds_unique (R.tendsto_homogeneous hc ht (R.G f))
  apply ((R.G.continuous.tendsto _).comp (R.tendsto_homogeneous hc ht f)).congr
  intro n
  have hr : 0 < (n:ℝ)+1 := by positivity
  have h : Commute R.G (t • (-R.yosida ((n:ℝ)+1))) := by
    apply ContinuousLinearMap.ext
    intro x
    change R.G (t • (-(((n:ℝ)+1) • R.K ((n:ℝ)+1) x))) =
      t • (-(((n:ℝ)+1) • R.K ((n:ℝ)+1) (R.G x)))
    rw [map_smul,map_neg,map_smul,R.commute hr]
  exact DFunLike.congr_fun h.exp_right.eq f

theorem ShiftFamily.homogeneous_derivative {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) (f : IntervalL2 L) :
    HasDerivWithinAt (fun τ => R.homogeneous τ (R.G f)) (-(R.homogeneous t f)) (Icc 0 T) t := by
  let g := fun u => R.homogeneous (projIcc 0 T hT u) f
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp
    (R.homogeneous_continuous hc hT f)).comp continuous_projIcc
  have hder := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (hg.intervalIntegrable 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have agree {u : ℝ} (hu : u ∈ Icc 0 T) : g u = R.homogeneous u f := by
    simp [g,projIcc_of_mem hT hu]
  rw [agree ht] at hder
  have H := hder.neg.add_const (R.G f)
  apply H.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  have hi := R.homogeneous_integral hc hu.1 f
  have eqi : (∫ τ in (0:ℝ)..u, g τ) = ∫ τ in (0:ℝ)..u, R.homogeneous τ f :=
    intervalIntegral.integral_congr (fun τ hτ => agree ((Icc_subset_Icc_right hu.2) (uIcc_of_le hu.1 ▸ hτ)))
  change R.homogeneous u (R.G f) = -(∫ τ in (0:ℝ)..u, g τ) + R.G f
  rw [eqi]
  exact eq_add_of_sub_eq hi

/-- Equality of graphs for the infinitesimal generator: its right derivative
at zero on real interval L² is precisely minus the KdV differential graph. -/
theorem ShiftFamily.generator_iff {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (x f : IntervalL2 L) : OperatorGraph L x f ↔
    HasDerivWithinAt (fun t => R.homogeneous t x) (-f) (Icc (0:ℝ) 1) 0 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · intro h
    rw [(R.graph x f).mp h]
    simpa [R.homogeneous_zero hc] using R.homogeneous_derivative hc zero_le_one h₀ f
  · intro hd
    have dh := R.G.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have h' : HasDerivWithinAt (fun t => R.homogeneous t (R.G x)) (R.G (-f)) (Icc (0:ℝ) 1) 0 :=
      dh.congr_of_mem (fun t ht => R.homogeneous_commute hc ht.1 x) h₀
    have dx := R.homogeneous_derivative hc zero_le_one h₀ x
    have uq := uniqueDiffOn_Icc zero_lt_one 0 h₀
    have eq := (h'.derivWithin uq).symm.trans (dx.derivWithin uq)
    rw [R.homogeneous_zero hc,map_neg] at eq
    exact (R.graph _ _).mpr (neg_injective eq).symm

end KdV
