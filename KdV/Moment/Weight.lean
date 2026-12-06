module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KdV.Moment

open Set MeasureTheory

noncomputable def weight (L t x : ℝ) : ℝ := (x - 4*t) / L - 2/3

theorem weight_x (L t x : ℝ) : HasDerivAt (weight L t) (1/L) x := by
  unfold weight
  convert ((((hasDerivAt_id x).sub_const (4*t)).div_const L).sub_const (2/3 : ℝ)) using 1
  rfl

theorem weight_t (L t x : ℝ) : HasDerivAt (fun s => weight L s x) (-4/L) t := by
  simpa [weight, id, Pi.sub_apply] using
    ((((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul 4)).div_const L).sub_const
      (2/3 : ℝ))

noncomputable def weightedFlux (k : ℝ) (w z z₁ z₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * (z x)^2 + 2 * w x * z x * z₂ x - 2 * k * z x * z₁ x - w x * (z₁ x)^2

theorem weightedFlux_derivative {k x z₃ : ℝ} {w z z₁ z₂ : ℝ → ℝ}
    (hw : HasDerivAt w k x) (hz : HasDerivAt z (z₁ x) x)
    (hz₁ : HasDerivAt z₁ (z₂ x) x) (hz₂ : HasDerivAt z₂ z₃ x) :
    HasDerivAt (weightedFlux k w z z₁ z₂)
      (k * (z x)^2 + 2 * w x * z x * z₁ x + 2 * w x * z x * z₃ - 3 * k * (z₁ x)^2) x := by
  unfold weightedFlux
  simp only [pow_two]
  convert ((((hw.mul (hz.mul hz)).add ((((hw.const_mul 2).mul hz).mul hz₂))).sub
    ((hz.const_mul (2*k)).mul hz₁)).sub (hw.mul (hz₁.mul hz₁))) using 1
  simp only [Pi.mul_apply]
  ring

theorem weightedFlux_endpoint (k : ℝ) (w z z₁ z₂ : ℝ → ℝ) (e : ℝ) (h : z₂ e = 0) :
    weightedFlux k w z z₁ z₂ e = w e * (z e)^2 - 2*k*z e*z₁ e - w e*(z₁ e)^2 := by
  simp [weightedFlux, h]

theorem weighted_density_derivative {w z : ℝ → ℝ} {t wt zt : ℝ}
    (hw : HasDerivAt w wt t) (hz : HasDerivAt z zt t) :
    HasDerivAt (fun s => -w s * (z s)^2) (-wt*(z t)^2 - 2*w t*z t*zt) t := by
  simp only [pow_two]
  convert (hw.neg.mul (hz.mul hz)) using 1
  simp only [Pi.mul_apply, Pi.neg_apply]
  ring

/-- Local balance for the weighted density, before applying the spatial FTC. -/
theorem weighted_balance (k w z y z₁ z₃ zt : ℝ)
    (h : zt + z₁ + z₃ = -(y * z₁ / 2)) :
    -(-4*k)*z^2 - 2*w*z*zt =
      3*k*(z^2 + z₁^2) + (k*z^2 + 2*w*z*z₁ + 2*w*z*z₃ - 3*k*z₁^2) + w*z*y*z₁ := by
  linear_combination (-2*w*z) * h

theorem weighted_flux_integral {a b k : ℝ} {w z z₁ z₂ z₃ : ℝ → ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt w k x ∧ HasDerivAt z (z₁ x) x ∧
      HasDerivAt z₁ (z₂ x) x ∧ HasDerivAt z₂ (z₃ x) x)
    (hint : IntervalIntegrable (fun x => k * (z x)^2 + 2*w x*z x*z₁ x +
      2*w x*z x*z₃ x - 3*k*(z₁ x)^2) volume a b) :
    (∫ x in a..b, (k * (z x)^2 + 2*w x*z x*z₁ x + 2*w x*z x*z₃ x - 3*k*(z₁ x)^2)) =
      weightedFlux k w z z₁ z₂ b - weightedFlux k w z z₁ z₂ a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro x hx
  obtain ⟨hw, hz, hz₁, hz₂⟩ := hd x hx
  exact weightedFlux_derivative hw hz hz₁ hz₂

end KdV.Moment
