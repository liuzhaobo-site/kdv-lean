module

public import KdV.Control.WeakProduct
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

noncomputable section
open MeasureTheory Set
namespace KdV

abbrev OnSegment (L : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0:ℝ) L, E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flattenProfile {L : ℝ} (h : 0 ≤ L) (f : OnSegment L E) (x : ℝ) := f (projIcc 0 L h x)

omit [NormedSpace ℝ E] in
theorem profile_memLp {L : ℝ} (h : 0 ≤ L) (f : OnSegment L E) :
    MemLp (flattenProfile h f) 2 (intervalMeasure L) :=
  MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (.of_forall fun x => f.norm_coe_le_norm (projIcc 0 L h x))

/-- Embed a continuous profile with its uniform norm in interval L². -/
def profileToLp {L : ℝ} (h : 0 ≤ L) : OnSegment L E →L[ℝ] Lp E 2 (intervalMeasure L) := by
  let A : OnSegment L E →ₗ[ℝ] Lp E 2 (intervalMeasure L) :=
    { toFun := fun f => (profile_memLp h f).toLp
      map_add' := fun f g => (profile_memLp h f).toLp_add (profile_memLp h g)
      map_smul' := fun c f => (profile_memLp h f).toLp_const_smul c }
  apply A.mkContinuous ‖Lp.const 2 (intervalMeasure L) (1:ℝ)‖
  intro f
  let v := Lp.const 2 (intervalMeasure L) (1:ℝ)
  calc
    ‖A f‖ ≤ ‖‖f‖ • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(profile_memLp h f).coeFn_toLp, Lp.coeFn_smul ‖f‖ v,
        Lp.coeFn_const 2 (intervalMeasure L) (1:ℝ)] with x hx hs hv
      change ‖((profile_memLp h f).toLp : Lp E 2 (intervalMeasure L)) x‖ ≤ _
      change v x = 1 at hv
      rw [hx, hs]
      simpa only [flattenProfile, Pi.smul_apply, hv, smul_eq_mul, mul_one, norm_norm] using
        f.norm_coe_le_norm (projIcc 0 L h x)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg f), mul_comm]

def integralAt {L : ℝ} (x : Icc (0:ℝ) L) : IntervalL2 L →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 (μ := intervalMeasure L) (s := Ioo 0 x.val)
    measurableSet_Ioo (measure_ne_top _ _) (1:ℝ))

theorem integralAt_eq {L : ℝ} (x : Icc (0:ℝ) L) (g : IntervalL2 L) :
    integralAt x g = ∫ t in (0:ℝ)..(x:ℝ), g t := by
  rw [integralAt, innerSL_apply_apply, L2.inner_indicatorConstLp_eq_setIntegral_inner,
    intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo]
  have hμ : (intervalMeasure L).restrict (Ioo 0 x.val) = volume.restrict (Ioo 0 x.val) := by
    rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl x.2.2)]
  simp [hμ]

def primitiveProfileCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] OnSegment L ℝ := by
  let A : IntervalL2 L →ₗ[ℝ] OnSegment L ℝ :=
    { toFun := fun g => ⟨fun x => integralAt x g, by
        simp only [integralAt_eq]
        have hi : IntervalIntegrable (⇑g) volume 0 L := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h]
          exact (Lp.memLp g).integrable (by norm_num)
        exact (continuousOn_iff_continuous_domRestrict.mp (uIcc_of_le h ▸
          intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc))⟩
      map_add' := by intro f g; ext x; exact (integralAt x).map_add f g
      map_smul' := by intro c f; ext x; exact (integralAt x).map_smul c f }
  apply A.mkContinuous (Real.sqrt L)
  intro g
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |integralAt x g| ≤ _
  rw [integralAt_eq]
  exact primitive_l2_bound x.2 g

def primitiveCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  (profileToLp h).comp (primitiveProfileCLM h)

def rightTraceCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] ℝ :=
  integralAt ⟨L,h,le_rfl⟩

theorem profileToLp_ae {b : ℝ} (h : 0 ≤ b) (f : OnSegment b E) :
    ⇑(profileToLp h f) =ᵐ[intervalMeasure b] flattenProfile h f :=
  (profile_memLp h f).coeFn_toLp

theorem primitiveCLM_ae {L : ℝ} (h : 0 ≤ L) (g : IntervalL2 L) :
    ⇑(primitiveCLM h g) =ᵐ[intervalMeasure L] fun x => ∫ t in (0:ℝ)..x, g t := by
  filter_upwards [profileToLp_ae h (primitiveProfileCLM h g),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  change (profileToLp h (primitiveProfileCLM h g)) x = _
  rw [hx]
  change integralAt (projIcc 0 L h x) g = _
  rw [integralAt_eq, projIcc_of_mem h ⟨hi.1.le, hi.2.le⟩]

theorem dirichletSlice_iff {L : ℝ} (h : 0 ≤ L) (y g : IntervalL2 L) :
    DirichletSlice L y g ↔ y = primitiveCLM h g ∧ rightTraceCLM h g = 0 := by
  rw [DirichletSlice]
  have htr : rightTraceCLM h g = ∫ t in (0:ℝ)..L, g t := integralAt_eq ⟨L,h,le_rfl⟩ g
  rw [htr]
  constructor
  · rintro ⟨hy,hr⟩
    refine ⟨Lp.ext ?_, hr⟩
    filter_upwards [hy, primitiveCLM_ae h g] with x hx hz
    exact hx.trans hz.symm
  · rintro ⟨rfl,hr⟩
    exact ⟨primitiveCLM_ae h g,hr⟩

end KdV
