module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open Set MeasureTheory intervalIntegral

namespace KdV.Estimates

/-- Squared Cauchy–Schwarz with the paper's spatial integral convention. -/
theorem integral_product_square {L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (uIcc 0 L)) (hv : ContinuousOn v (uIcc 0 L)) :
    (∫ x in 0..L, u x*v x)^2 ≤ (∫ x in 0..L, (u x)^2)*(∫ x in 0..L, (v x)^2) := by
  have hp (t : ℝ) : 0 ≤ (∫ x in 0..L, (u x)^2)*(t*t)+
      (2*(∫ x in 0..L, u x*v x))*t+(∫ x in 0..L, (v x)^2) := by
    calc
      0 ≤ ∫ x in 0..L, (t*u x+v x)^2 := integral_nonneg_of_forall hL (fun _ => sq_nonneg _)
      _ = ∫ x in 0..L, ((u x)^2*(t*t)+(u x*v x)*(2*t))+(v x)^2 :=
        integral_congr (fun x _ => by ring)
      _ = _ := by
        have h1 : IntervalIntegrable (fun x => (u x)^2*(t*t)) volume 0 L :=
          ((hu.pow 2).mul continuousOn_const).intervalIntegrable
        have h2 : IntervalIntegrable (fun x => (u x*v x)*(2*t)) volume 0 L :=
          ((hu.mul hv).mul continuousOn_const).intervalIntegrable
        rw [integral_add (g := fun x => (v x)^2) (h1.add h2) (hv.pow 2).intervalIntegrable,integral_add h1 h2,
          intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
        ring
  have h := discrim_le_zero hp
  unfold discrim at h
  nlinarith only [h]

theorem L1_square_le_L2_square {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc 0 L)) :
    (∫ x in 0..L, |f x|)^2 ≤ L * ∫ x in 0..L, (f x)^2 := by
  simpa [intervalIntegral.integral_const, smul_eq_mul, sq_abs] using
    (integral_product_square hL (u := fun _ => 1) continuousOn_const hf.abs)

end KdV.Estimates
