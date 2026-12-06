module

public import KdV.Control.WeakEquation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public section

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace KdV

theorem primitive_l2_bound {L x : ℝ} (hx : x ∈ Icc 0 L) (v : IntervalL2 L) :
    |∫ s in (0:ℝ)..x, v s| ≤ Real.sqrt L * ‖v‖ := by
  let A := Ioo (0:ℝ) x
  have hs : A ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl hx.2
  have hμ : (intervalMeasure L) A = volume A := by
    rw [intervalMeasure, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs]
  have hf : (intervalMeasure L) A ≠ ⊤ := by rw [hμ]; exact measure_Ioo_lt_top.ne
  let e := indicatorConstLp 2 (μ := intervalMeasure L) (s := A) measurableSet_Ioo hf (1:ℝ)
  have hn : ‖e‖ = Real.sqrt x := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, hμ, A, Real.volume_Ioo, hx.1, Real.sqrt_eq_rpow]
  have he := L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ v (s := A) measurableSet_Ioo (1:ℝ) hf
  have hI : (intervalMeasure L).restrict A = volume.restrict A := by
    rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hs]
  have hv : ⟪e, v⟫ = ∫ s in (0:ℝ)..x, v s := by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    simpa [hI, Real.inner_apply] using he
  rw [← hv]
  exact (abs_real_inner_le_norm e v).trans (by rw [hn]; gcongr; exact hx.2)

theorem dirichlet_linf_bound {L : ℝ} {y g : IntervalL2 L} (hy : DirichletSlice L y g) :
    ∀ᵐ x ∂intervalMeasure L, |y x| ≤ Real.sqrt L * ‖g‖ := by
  filter_upwards [hy.1, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  rw [hx]
  exact primitive_l2_bound ⟨hi.1.le, hi.2.le⟩ g

/-- Spatial part of the energy-class bilinear estimate f gₓ ∈ L¹ₜL²ₓ. -/
theorem weak_slice_product {L : ℝ} {y g : IntervalL2 L} (hy : DirichletSlice L y g)
    (v : IntervalL2 L) :
    ∃ h : MemLp (fun x => y x * v x) 2 (intervalMeasure L),
      ‖h.toLp‖ ≤ (Real.sqrt L * ‖g‖) * ‖v‖ := by
  let C := Real.sqrt L * ‖g‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hma : AEStronglyMeasurable (fun x => y x * v x) (intervalMeasure L) :=
    (Lp.aestronglyMeasurable y).mul (Lp.aestronglyMeasurable v)
  have hb : ∀ᵐ x ∂intervalMeasure L, ‖y x*v x‖ ≤ ‖(C • v : IntervalL2 L) x‖ := by
    filter_upwards [dirichlet_linf_bound hy, Lp.coeFn_smul C v] with x hx hv
    rw [hv]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hp := (Lp.memLp (C • v)).mono hma hb
  refine ⟨hp, ?_⟩
  calc
    ‖hp.toLp‖ ≤ ‖C • v‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hp.coeFn_toLp, hb] with x hx h; simpa [hx] using h)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

end KdV
