module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KdV.Lift

noncomputable def lifted (v : ℝ) : ℝ := 6 * v + v ^ 2 / 2

theorem lifted_derivative {z : ℝ → ℝ} {x z₁ : ℝ}
    (h : HasDerivAt z z₁ x) :
    HasDerivAt (fun q => lifted (z q)) ((6 + z x) * z₁) x := by
  unfold lifted
  simp only [pow_two]
  convert (h.const_mul 6).add ((h.mul h).div_const 2) using 1
  ring

theorem lifted_second {z z₁ : ℝ → ℝ} {x z₂ : ℝ}
    (hz : HasDerivAt z (z₁ x) x) (h₁ : HasDerivAt z₁ z₂ x) :
    HasDerivAt (fun q => (6 + z q) * z₁ q) ((6 + z x) * z₂ + (z₁ x)^2) x := by
  convert (((hasDerivAt_const x (6 : ℝ)).add hz).mul h₁) using 1
  simp only [Pi.add_apply]
  ring

theorem lifted_third {z z₁ z₂ : ℝ → ℝ} {x z₃ : ℝ}
    (hz : HasDerivAt z (z₁ x) x) (h₁ : HasDerivAt z₁ (z₂ x) x)
    (h₂ : HasDerivAt z₂ z₃ x) :
    HasDerivAt (fun q => (6 + z q) * z₂ q + (z₁ q)^2)
      ((6 + z x) * z₃ + 3 * z₁ x * z₂ x) x := by
  simp only [pow_two]
  convert ((((hasDerivAt_const x (6 : ℝ)).add hz).mul h₂).add (h₁.mul h₁)) using 1
  simp only [Pi.add_apply]
  ring

theorem airylift_of_lax (u y z y₁ z₁ z₃ : ℝ)
    (h₃ : z₃ = (1 - z / 6) * y₁ - z₁ * y / 6)
    (hr : u + (1 + y / 3) * z₁ + (1 - z / 6) * y₁ = 0) :
    u + z₁ + z₃ = -(y * z₁ / 2) := by
  rw [h₃]
  linear_combination hr

theorem nonlinear_identity (u y z z₁ z₂ z₃ : ℝ)
    (hₐ : u + z₁ + z₃ = -(y * z₁ / 2))
    (h₂ : z₂ = (1 - z / 6) * y) :
    (6 + z) * u + (6 + z) * z₁ + ((6 + z) * z₃ + 3 * z₁ * z₂)
      = -(z * y * z₁) := by
  rw [h₂]
  linear_combination (6 + z) * hₐ

end KdV.Lift
