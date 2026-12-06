module

public import KdV.Operator.Balakrishnan
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set NormedSpace
open scoped RealInnerProductSpace

namespace KdV

/-- Bounded approximation λ A(λ+A)⁻¹ of the spatial generator. -/
def ShiftFamily.yosida {L : ℝ} (R : ShiftFamily L) (r : ℝ) :=
  r • R.K r

theorem ShiftFamily.yosida_pair {L : ℝ} (R : ShiftFamily L) {r : ℝ} (hr : 0 < r)
    (x : IntervalL2 L) :
    OperatorGraph L (x - r⁻¹ • R.yosida r x) (R.yosida r x) := by
  apply (R.graph _ _).mpr
  change x - r⁻¹ • (r • R.K r x) = R.G (r • R.K r x)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, map_smul]
  exact sub_eq_iff_eq_add.mpr ((R.right hr x).symm.trans (add_comm ..))

theorem ShiftFamily.yosida_accretive {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {r : ℝ} (hr : 0 < r) (x : IntervalL2 L) : 0 ≤ ⟪R.yosida r x, x⟫ := by
  have h := operator_energy hc (R.yosida_pair hr x)
  rw [inner_sub_right,real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg ‖R.yosida r x‖),
    sq_nonneg (greenP L (greenParameter L (R.yosida r x)) (R.yosida r x) 0)]

theorem ShiftFamily.yosida_on_domain {L : ℝ} (R : ShiftFamily L) {r : ℝ} (hr : 0 < r)
    (x : IntervalL2 L) : R.yosida r (R.G x) = x - R.K r x := by
  change r • R.K r (R.G x) = x - R.K r x
  rw [R.commute hr]
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans (R.right hr x))

/-- Semigroup of the bounded approximating generator, before taking the strong limit. -/
def ShiftFamily.yosidaEvolution {L : ℝ} (R : ShiftFamily L) (r t : ℝ) :
    IntervalL2 L →L[ℝ] IntervalL2 L := exp (t • (-R.yosida r))

theorem ShiftFamily.yosida_deriv {L : ℝ} (R : ShiftFamily L) (r t : ℝ) (x : IntervalL2 L) :
    HasDerivAt (fun s => R.yosidaEvolution r s x)
      (-(R.yosida r (R.yosidaEvolution r t x))) t := by
  simpa [yosidaEvolution] using
    (hasDerivAt_exp_smul_const' (-R.yosida r) t).clm_apply (hasDerivAt_const t x)

theorem ShiftFamily.yosida_contraction {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : IntervalL2 L) :
    ‖R.yosidaEvolution r t x‖ ≤ ‖x‖ := by
  let y := fun s => R.yosidaEvolution r s x
  have hd (s : ℝ) := (R.yosida_deriv r s x).norm_sq
  have hmono : Antitone (fun s => ‖y s‖^2) := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv,inner_neg_right,real_inner_comm]
    linarith [R.yosida_accretive hc hr (y s)]
  have h := hmono ht
  change ‖R.yosidaEvolution r t x‖^2 ≤ ‖R.yosidaEvolution r 0 x‖^2 at h
  simpa [yosidaEvolution] using (le_of_sq_le_sq h (norm_nonneg _))

end KdV
