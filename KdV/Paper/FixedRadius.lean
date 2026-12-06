module
public import KdV.Paper.FractionalEndpoints
public import KdV.Control.ZeroExtension
@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology
namespace KdV

/-- The real-only variant of the extension cost: admissible whole-line
extensions agree with the real interval control and are real everywhere a.e. -/
def realExtensionNorms {T : ℝ} (s : ℝ) (u : IntervalL2 T) : Set ℝ :=
  {a | ∃ U W : WholeL2, (∀ᵐ t ∂(volume : Measure ℝ), (U t).im = 0) ∧
    (∀ᵐ t ∂intervalMeasure T, U t = (u t : ℂ)) ∧
    (∀ᵐ ξ ∂(volume : Measure ℝ), W ξ = fourierWeight s ξ • (𝓕 U) ξ) ∧ a = ‖W‖}

theorem realExtensionNorms_subset {T s : ℝ} (u : IntervalL2 T) :
    realExtensionNorms s u ⊆ extensionNorms s u := by
  rintro a ⟨U,W,_,hu,hw,ha⟩
  exact ⟨U,W,hu,hw,ha⟩

theorem restrictionNorm_le_real {T s : ℝ} (hs : 0 ≤ s) (u : IntervalL2 T)
    (he : (realExtensionNorms s u).Nonempty) : restrictionNorm s u ≤ sInf (realExtensionNorms s u) := by
  apply le_csInf he
  intro a h
  exact csInf_le ⟨‖u‖,fun _ ha => norm_le_extension hs ha⟩ (realExtensionNorms_subset u h)

/-- At order zero, the real extension by zero attains the restriction
infimum, with either real or complex extensions allowed. -/
theorem extensionNorms_zero_attained {T : ℝ} (u : IntervalL2 T) : ‖u‖ ∈ realExtensionNorms 0 u := by
  let D := Ioo (0:ℝ) T
  let f := fun t => (u t : ℂ)
  have hf : MemLp f 2 (intervalMeasure T) := (Lp.memLp u).ofReal
  have hU : MemLp (D.indicator f) 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hf
  let U : WholeL2 := hU.toLp
  have e : ⇑U =ᵐ[volume] D.indicator f := hU.coeFn_toLp
  have hu : ‖U‖ = ‖u‖ := by
    rw [show U = hU.toLp from rfl,Lp.norm_toLp,Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae hf.aestronglyMeasurable (Lp.aestronglyMeasurable u)
      (ae_of_all _ (fun x => Complex.norm_real _))
  refine ⟨U,𝓕 U,?_,?_,?_,hu.symm.trans (Lp.norm_fourier_eq U).symm⟩
  · filter_upwards [e] with t he
    rw [he]
    by_cases ht : t ∈ D <;> simp [ht,f]
  · filter_upwards [e.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
    exact ht.trans (indicator_of_mem hm _)
  · exact ae_of_all _ (fun t => by simp [fourierWeight])

theorem restrictionNorm_zero {T : ℝ} (u : IntervalL2 T) :
    restrictionNorm 0 u = ‖u‖ ∧ sInf (realExtensionNorms 0 u) = ‖u‖ := by
  have hr := extensionNorms_zero_attained u
  have hc := realExtensionNorms_subset u hr
  exact ⟨le_antisymm (csInf_le ⟨‖u‖,fun _ ha => norm_le_extension le_rfl ha⟩ hc)
    (norm_le_restrictionNorm le_rfl u ⟨_,hc⟩),
    le_antisymm (csInf_le ⟨‖u‖,fun _ ha => norm_le_extension le_rfl (realExtensionNorms_subset u ha)⟩ hr)
      (le_csInf ⟨_,hr⟩ fun _ ha => norm_le_extension le_rfl (realExtensionNorms_subset u ha))⟩

theorem ShiftFamily.powerGraph_zero_iff {L : ℝ} (R : ShiftFamily L) (x y : IntervalL2 L) :
    (x,y) ∈ R.powerGraph 0 ↔ x = y := by
  rw [R.mem_powerGraph]
  simp [ShiftFamily.numerator,ShiftFamily.denominator,ShiftFamily.inverseIter]

/-- The project's graph norm is max of the state and image norm; the sum
graph norm is bounded by twice that norm, including at s=0. -/
theorem ShiftFamily.graphNorm_compares_sum {L : ℝ} (R : ShiftFamily L) (s : ℝ) (p : R.powerGraph s) :
    ‖p‖ ≤ ‖p.val.1‖+‖p.val.2‖ ∧ ‖p.val.1‖+‖p.val.2‖ ≤ 2*‖p‖ := by
  let a := ‖p.val.1‖
  let b := ‖p.val.2‖
  change max a b ≤ a+b ∧ a+b ≤ 2*max a b
  exact ⟨max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)),
    by linarith [le_max_left a b,le_max_right a b]⟩

/-- Common witnesses for the quantitative energy obstruction and all the
fractional endpoint problems. The original time, radius, amplitude threshold,
lower-bound constant and smooth direction are chosen before s. -/
theorem fixedRadius_of_obstruction {L : ℝ} (H : ObstructionAt L) :
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
    ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧
      (∀ T ∈ Ioc (0:ℝ) T₀, ∀ ρ ∈ Ioo (0:ℝ) r, ∀ u : IntervalL2 T, ‖u‖ < η →
        (∃ y, EnergySolution L T (ρ • testState ψ) u y) ∧
        ∀ y, EnergySolution L T (ρ • testState ψ) u y → c*ρ ≤ ‖y T‖) ∧
      ∀ (R : ShiftFamily L) (s : ℝ), 0 ≤ s → ∃ p : R.powerGraph s,
        R.inclusion s p = testState ψ ∧
        Tendsto (fun ρ : ℝ => ρ • p) (𝓝 0) (𝓝 0) ∧
        ∀ T ∈ Ioc (0:ℝ) T₀, ∀ ρ ∈ Ioo (0:ℝ) r, ∀ u : IntervalL2 T,
          (extensionNorms s u).Nonempty → restrictionNorm s u < η →
          (∀ y, EnergySolution L T (R.inclusion s (ρ • p)) u y → c*ρ ≤ ‖y T‖) ∧
          ¬ EnergyReach L T (R.inclusion s (ρ • p)) u 0 := by
  obtain ⟨T₀,η,r,c,hT₀,hη,hr,hc,ψ,hψ,bound⟩ := H
  refine ⟨T₀,η,r,c,hT₀,hη,hr,hc,ψ,hψ,fun T ht ρ hρ => bound T ht.1 ht.2 ρ hρ.1 hρ.2,?_⟩
  intro R s hs
  obtain ⟨p,he⟩ := R.test_mem_power hs ψ
  refine ⟨p,he,?_,?_⟩
  · have lim : Tendsto (fun ρ : ℝ => ρ • p) (𝓝 0) (𝓝 ((0:ℝ) • p)) :=
      (continuous_id.smul continuous_const : Continuous (fun ρ : ℝ => ρ • p)).tendsto 0
    rwa [zero_smul] at lim
  · intro T ht ρ hρ u hExt hN
    have B := (bound T ht.1 ht.2 ρ hρ.1 hρ.2 u ((norm_le_restrictionNorm hs u hExt).trans_lt hN)).2
    rw [map_smul,he]
    refine ⟨B,?_⟩
    rintro ⟨y,hy,hzero⟩
    have bad := B y hy
    rw [hzero,norm_zero] at bad
    exact (not_lt_of_ge bad) (mul_pos hc hρ.1)

/-- Any stronger solution class, including one requiring further compatibility,
inherits the same lower bound, without requiring existence in the smaller class. -/
theorem strongerClass_inherits {L T ρ c : ℝ} {x : IntervalL2 L} {u : IntervalL2 T}
    {S : (ℝ → IntervalL2 L) → Prop} (incl : ∀ y, S y → EnergySolution L T x u y)
    (bound : ∀ y, EnergySolution L T x u y → c*ρ ≤ ‖y T‖) :
    ∀ y, S y → c*ρ ≤ ‖y T‖ := fun y hy => bound y (incl y hy)

end KdV
