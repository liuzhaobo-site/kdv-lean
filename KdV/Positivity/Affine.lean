module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory intervalIntegral Set

public section

namespace KdV.Positivity

/-- Double integration by parts with clamped data on the factor θ.
The differentiability hypotheses are restricted to the closed interval. -/
theorem clamped_ibp_twice {L : ℝ} {θ θ₁ θ₂ v v₁ v₂ : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (hθ₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x)
    (hv : ∀ x ∈ uIcc 0 L, HasDerivAt v (v₁ x) x)
    (hv₁ : ∀ x ∈ uIcc 0 L, HasDerivAt v₁ (v₂ x) x)
    (hθ₂ : ContinuousOn θ₂ (uIcc 0 L)) (hv₂ : ContinuousOn v₂ (uIcc 0 L))
    (ha : θ 0 = 0) (hb : θ L = 0) (hc : θ₁ 0 = 0) (hd : θ₁ L = 0) :
    (∫ x in 0..L, θ₂ x * v x) = ∫ x in 0..L, θ x * v₂ x := by
  have hI : IntervalIntegrable (fun x => θ₂ x * v x) volume 0 L :=
    (hθ₂.mul (fun x hx => (hv x hx).continuousAt.continuousWithinAt)).intervalIntegrable
  have hK : IntervalIntegrable (fun x => θ x * v₂ x) volume 0 L :=
    (ContinuousOn.mul (fun x hx => (hθ x hx).continuousAt.continuousWithinAt) hv₂).intervalIntegrable
  have hF := integral_eq_sub_of_hasDerivAt (f := fun x => θ₁ x*v x-θ x*v₁ x)
    (f' := fun x => θ₂ x*v x-θ x*v₂ x) (a := 0) (b := L) (fun x hx => by
      convert ((hθ₁ x hx).mul (hv x hx)).sub ((hθ x hx).mul (hv₁ x hx)) using 1; ring)
    (hI.sub hK)
  rw [integral_sub hI hK] at hF
  simpa [ha, hb, hc, hd, sub_eq_zero] using hF

/-- Polynomial integration used in the explicit unscaled weight. -/
private theorem cubic_integral (A B C D L : ℝ) :
    (∫ x in 0..L, A+B*x+C*x^2+D*x^3) = A*L+B/2*L^2+C/3*L^3+D/4*L^4 := by
  let P := fun x : ℝ => A*x+B/2*x^2+C/3*x^3+D/4*x^4
  have hd : ∀ x : ℝ, HasDerivAt P (A+B*x+C*x^2+D*x^3) x := by
    intro x
    have hx := hasDerivAt_id x
    convert (((hx.const_mul A).add ((hx.pow 2).const_mul (B/2))).add
      ((hx.pow 3).const_mul (C/3))).add ((hx.pow 4).const_mul (D/4)) using 1 <;>
      simp [P, id, Pi.add_def]; ring
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) 0 L)
  simpa [P] using h

theorem affine_weight_integral {L : ℝ} (hL : L ≠ 0) (a b : ℝ) :
    (∫ x in 0..L, (2/3-x/L)*(a+b*x)^2) = L/6*a^2-L^3/36*b^2 := by
  calc
    _ = ∫ x in 0..L, 2*a^2/3 + (4*a*b/3-a^2/L)*x +
        (2*b^2/3-2*a*b/L)*x^2 + (-b^2/L)*x^3 :=
      integral_congr (fun x _ => by ring)
    _ = _ := by rw [cubic_integral]; field_simp; ring

/-- The exact diagonal formula for Q on affine functions. -/
theorem affine_Q {L : ℝ} (hL : L ≠ 0) {θ θ₁ θ₂ : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (hθ₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x)
    (hθ₂ : ContinuousOn θ₂ (uIcc 0 L))
    (ha : θ 0 = 0) (hb : θ L = 0) (hc : θ₁ 0 = 0) (hd : θ₁ L = 0) (a b : ℝ) :
    (∫ x in 0..L, (θ₂ x/2-(x/L-2/3))*(a+b*x)^2) =
      L/6*a^2 + ((∫ x in 0..L, θ x)-L^3/36)*b^2 := by
  have haf (x : ℝ) : HasDerivAt (fun t => a+b*t) b x := by
    simpa using (hasDerivAt_id x).const_mul b |>.const_add a
  have hv (x : ℝ) : HasDerivAt (fun t => (a+b*t)^2/2) ((a+b*x)*b) x := by
    convert ((haf x).pow 2).div_const 2 using 1; ring
  have hv₁ (x : ℝ) : HasDerivAt (fun t => (a+b*t)*b) (b^2) x := by
    simpa [pow_two] using (haf x).mul_const b
  have hpair := clamped_ibp_twice hθ hθ₁ (fun x _ => hv x) (fun x _ => hv₁ x)
    hθ₂ continuousOn_const ha hb hc hd
  calc
    _ = ∫ x in 0..L, θ₂ x*((a+b*x)^2/2)+(2/3-x/L)*(a+b*x)^2 :=
      integral_congr (fun x _ => by ring)
    _ = _ := by
      rw [integral_add (f := fun x => θ₂ x*((a+b*x)^2/2))
        (g := fun x => (2/3-x/L)*(a+b*x)^2) (hθ₂.mul (by fun_prop)).intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) 0 L), hpair, intervalIntegral.integral_mul_const,
        affine_weight_integral hL]; ring

end KdV.Positivity
