module

public import KdV.Operator.FractionalGraph

public section
namespace KdV
open MeasureTheory Set

/-- The chosen bounded inverses produce the same operator on every positive shift. -/
theorem ShiftFamily.canonical {L : ℝ} (hc : Critical L) (R S : ShiftFamily L) :
    R.G = S.G ∧ ∀ t, 0 < t → R.K t = S.K t := by
  have hG : R.G = S.G := by
    apply ContinuousLinearMap.ext; intro x
    exact operatorGraph_inverse_unique hc ((R.graph _ _).mpr rfl) ((S.graph _ _).mpr rfl)
  refine ⟨hG,?_⟩
  intro t ht
  apply ContinuousLinearMap.ext; intro x
  have hh := S.right ht x
  rw [← hG] at hh
  exact (congrArg (R.K t) hh.symm).trans (R.left ht _)

/-- Although positive-axis resolvents were constructed by choice, the power graph is choice independent. -/
theorem ShiftFamily.powerGraph_canonical {L : ℝ} (hc : Critical L) (R S : ShiftFamily L) (s : ℝ) :
    R.powerGraph s = S.powerGraph s := by
  obtain ⟨hG,hK⟩ := R.canonical hc S
  have hpow (n : ℕ) : R.inverseIter n = S.inverseIter n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [ShiftFamily.inverseIter, hG,ih]
  have hN (a : ℝ) : R.regularizedPower a = S.regularizedPower a := by
    unfold ShiftFamily.regularizedPower
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp only [ShiftFamily.kernel, ShiftFamily.resolvent, hG, hK t ht]
  ext p
  rcases p with ⟨x,y⟩
  simp only [R.mem_powerGraph, S.mem_powerGraph, ShiftFamily.denominator, ShiftFamily.numerator,
    hpow,hN]

end KdV
