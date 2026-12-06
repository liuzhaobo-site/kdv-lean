module

public import KdV.Operator.Shifts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

namespace KdV
open MeasureTheory Set

theorem ShiftFamily.commute {L : ℝ} (R : ShiftFamily L) {t : ℝ} (ht : 0 < t) (x : IntervalL2 L) :
    R.K t (R.G x) = R.G (R.K t x) := by
  have H := congrArg R.G (R.right ht x)
  rw [map_add,map_smul] at H
  exact (congrArg (R.K t) H.symm).trans (R.left ht _)

theorem ShiftFamily.continuous_shift_op {L : ℝ} (R : ShiftFamily L) : ContinuousOn R.K (Ioi 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hm : 0 < ‖R.G‖+1 := by positivity
  refine ⟨ε/(‖R.G‖+1),div_pos hε hm,?_⟩
  intro s hs hd
  rw [dist_eq_norm]
  rw [Real.dist_eq,abs_sub_comm] at hd
  calc
    _ ≤ |t-s| * ‖R.G‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      rw [sub_apply, R.difference hs ht x, norm_smul, Real.norm_eq_abs, mul_assoc]
      gcongr
      exact (R.contract hs _).trans ((R.G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.contract ht _) (norm_nonneg _)))
    _ ≤ |t-s| * (‖R.G‖+1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hm).mp hd

def ShiftFamily.resolvent {L : ℝ} (R : ShiftFamily L) (t : ℝ) :=
  R.G.comp (R.K t)

theorem ShiftFamily.resolvent_norm {L : ℝ} (R : ShiftFamily L) {t : ℝ} (ht : 0 < t) :
    ‖R.resolvent t‖ ≤ ‖R.G‖ ∧ ‖R.resolvent t‖ ≤ 2/t := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (R.G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.contract ht x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖R.G (R.K t x)‖ ≤ _
    rw [← R.commute ht x]
    exact (R.core_bound ((R.graph _ _).mpr rfl) ht).trans_eq (by ring)

def ShiftFamily.kernel {L : ℝ} (R : ShiftFamily L) (α t : ℝ) :=
  t ^ (α-1) • R.resolvent t

/-- Operator-norm Bochner integrability of t^(α−1)(t+A)⁻¹, including both improper ends. -/
theorem ShiftFamily.kernel_integrable {L : ℝ} (R : ShiftFamily L) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IntegrableOn (R.kernel α) (Ioi 0) := by
  have hc : ContinuousOn (R.kernel α) (Ioi 0) := by
    have hr : ContinuousOn (fun t : ℝ => t^(α-1)) (Ioi 0) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))
    have hG : ContinuousOn (R.resolvent) (Ioi 0) :=
      ((ContinuousLinearMap.compL ℝ _ _ _ R.G).continuous.comp_continuousOn R.continuous_shift_op)
    exact hr.smul hG
  have hsmall : IntegrableOn (fun t : ℝ => t^(α-1) * ‖R.G‖) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr (by linarith [hα.1])).mul_const _
  have hlarge : IntegrableOn (fun t : ℝ => t^(α-2) * 2) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hα.2] : α-2 < -1) zero_lt_one).mul_const _
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
  apply IntegrableOn.union
  · apply IntegrableOn.congr_set_ae (t := Ioo 0 1) _ Ioo_ae_eq_Ioc.symm
    apply hsmall.mono' ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    rw [kernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (R.resolvent_norm ht.1).1 (Real.rpow_nonneg ht.1.le _)
  · apply hlarge.mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [kernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
    calc
      _ ≤ t^(α-1)*(2/t) := mul_le_mul_of_nonneg_left (R.resolvent_norm ht').2 (Real.rpow_nonneg ht'.le _)
      _ = t^(α-2)*2 := by rw [show α-2=α-1-1 by ring, Real.rpow_sub_one ht'.ne' (α-1)]; ring

/-- The bounded regularizer z⁻¹ z^α applied to A, for 0<α<1. -/
def ShiftFamily.regularizedPower {L : ℝ} (R : ShiftFamily L) (α : ℝ) :
    IntervalL2 L →L[ℝ] IntervalL2 L :=
  (Real.sin (Real.pi*α)/Real.pi) • ∫ t in Ioi 0, R.kernel α t

theorem ShiftFamily.regularized_commute {L : ℝ} (R : ShiftFamily L) {α : ℝ}
    (hα : α ∈ Ioo 0 1) (x : IntervalL2 L) :
    R.regularizedPower α (R.G x) = R.G (R.regularizedPower α x) := by
  let h := R.kernel_integrable hα
  simp only [regularizedPower, smul_apply, map_smul]
  congr 1
  have hxx := (ContinuousLinearMap.apply ℝ (IntervalL2 L) x).integrable_comp h
  simp only [ContinuousLinearMap.apply_apply] at hxx
  rw [ContinuousLinearMap.integral_apply h, ContinuousLinearMap.integral_apply h, ← R.G.integral_comp_comm hxx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simp only [kernel, resolvent, smul_apply, ContinuousLinearMap.comp_apply, map_smul, R.commute ht x]

end KdV
