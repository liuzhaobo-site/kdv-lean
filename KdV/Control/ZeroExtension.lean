module

public import KdV.Control.Spaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
@[expose] public section

open Set MeasureTheory
namespace KdV

theorem nested_interval_measure {T S : ℝ} (h : T ≤ S) :
    (intervalMeasure S).restrict (Ioo 0 T) = intervalMeasure T := by
  rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl h)]

theorem zeroExtend_mem {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    MemLp ((Ioo 0 T).indicator (⇑u)) 2 (intervalMeasure S) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, nested_interval_measure h]
  exact Lp.memLp u

noncomputable def zeroExtend {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) : IntervalL2 S :=
  (zeroExtend_mem h u).toLp

theorem norm_zeroExtend {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    ‖zeroExtend h u‖ = ‖u‖ := by
  rw [zeroExtend, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    nested_interval_measure h]

theorem zeroExtend_agrees {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    ⇑(zeroExtend h u) =ᵐ[intervalMeasure T] u := by
  have he := (zeroExtend_mem h u).coeFn_toLp
  have he' := he.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo le_rfl h)))
  filter_upwards [he', ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
  simpa [zeroExtend, Set.indicator_of_mem hmem] using ht

end KdV
