module

public import KdV.Paper.Obstruction
public import KdV.Control.TestOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

open MeasureTheory Set
namespace KdV

/-- Real graph of ∂+∂³ on the interval, expressed via absolutely continuous
representatives and their successive weak derivatives. -/
def OperatorGraph (L : ℝ) (x f : IntervalL2 L) : Prop :=
  ∃ v p q d : ℝ → ℝ, MemLp d 2 (intervalMeasure L) ∧
    ⇑x =ᵐ[intervalMeasure L] v ∧
    (∀ᵐ t ∂intervalMeasure L, f t = p t + d t) ∧
    v 0 = 0 ∧ v L = 0 ∧ p L = 0 ∧
    ∀ b ∈ Icc 0 L,
      v b - v 0 = ∫ t in (0:ℝ)..b, p t ∧
      p b - p 0 = ∫ t in (0:ℝ)..b, q t ∧
      q b - q 0 = ∫ t in (0:ℝ)..b, d t

def IntegerGraph (L : ℝ) : ℕ → IntervalL2 L → IntervalL2 L → Prop
  | 0, x, f => x = f
  | n+1, x, f => ∃ y, OperatorGraph L x y ∧ IntegerGraph L n y f

private theorem test_ftc {L : ℝ} (v : SmoothInput L) (b : ℝ) :
    v b - v 0 = ∫ t in (0:ℝ)..b, testDerivative v t := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun t _ => (v.contDiff.differentiable (by simp) t).hasDerivAt
  · exact (testDerivative v).contDiff.continuous.intervalIntegrable _ _

theorem test_in_operatorGraph {L : ℝ} (v : SmoothInput L) :
    OperatorGraph L (testState v) (testState (testKdV v)) := by
  let p := testDerivative v
  let q := testDerivative p
  let d := testDerivative q
  obtain ⟨h₀, hL, hp⟩ := test_iterate_boundary v 0
  refine ⟨v, p, q, d, smooth_memLp d, (smooth_memLp v).coeFn_toLp,
    (smooth_memLp (testKdV v)).coeFn_toLp, h₀, hL, hp, ?_⟩
  exact fun b _ => ⟨test_ftc v b, test_ftc p b, test_ftc q b⟩

theorem test_in_integerGraph {L : ℝ} (n : ℕ) (v : SmoothInput L) :
    IntegerGraph L n (testState v) (testState (testKdV^[n] v)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    exact ⟨testState (testKdV v), test_in_operatorGraph v,
      by simpa only [Function.iterate_succ_apply] using ih (testKdV v)⟩

end KdV
