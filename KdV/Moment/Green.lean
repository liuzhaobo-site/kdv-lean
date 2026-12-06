module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The spatial Green formula for ∂ₓ+∂ₓ³ and its endpoint reduction. -/
namespace KdV.Moment

open Set MeasureTheory

noncomputable def greenFlux (f f₁ f₂ h h₁ h₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * h x + f₂ x * h x - f₁ x * h₁ x + f x * h₂ x

theorem greenFlux_derivative {f f₁ f₂ h h₁ h₂ : ℝ → ℝ} {x f₃ h₃ : ℝ}
    (hf : HasDerivAt f (f₁ x) x) (hf₁ : HasDerivAt f₁ (f₂ x) x)
    (hf₂ : HasDerivAt f₂ f₃ x) (hh : HasDerivAt h (h₁ x) x)
    (hh₁ : HasDerivAt h₁ (h₂ x) x) (hh₂ : HasDerivAt h₂ h₃ x) :
    HasDerivAt (greenFlux f f₁ f₂ h h₁ h₂)
      ((f₁ x + f₃) * h x + f x * (h₁ x + h₃)) x := by
  unfold greenFlux
  convert ((((hf.mul hh).add (hf₂.mul hh)).sub (hf₁.mul hh₁)).add (hf.mul hh₂)) using 1
  ring

theorem greenFlux_endpoint (f f₁ f₂ h h₁ h₂ z₁ : ℝ → ℝ) (e : ℝ)
    (hh₁ : h₁ e = 0) (hh₂ : h₂ e = -h e) (hf₂ : f₂ e = (z₁ e)^2) :
    greenFlux f f₁ f₂ h h₁ h₂ e = h e * (z₁ e)^2 := by
  unfold greenFlux
  rw [hh₁, hh₂, hf₂]
  ring

/-- At fixed time, integrate the Airy terms against the real mode.
The input derivatives are needed only on the closed spatial segment. -/
theorem airy_green_integral {a b : ℝ} {f f₁ f₂ f₃ h h₁ h₂ h₃ : ℝ → ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧
      HasDerivAt f₂ (f₃ x) x ∧ HasDerivAt h (h₁ x) x ∧ HasDerivAt h₁ (h₂ x) x ∧
      HasDerivAt h₂ (h₃ x) x)
    (hint : IntervalIntegrable (fun x => (f₁ x + f₃ x) * h x + f x * (h₁ x + h₃ x)) volume a b) :
    (∫ x in a..b, ((f₁ x + f₃ x) * h x + f x * (h₁ x + h₃ x))) =
      greenFlux f f₁ f₂ h h₁ h₂ b - greenFlux f f₁ f₂ h h₁ h₂ a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro x hx
  obtain ⟨hf, hf₁, hf₂, hh, hh₁, hh₂⟩ := hd x hx
  exact greenFlux_derivative hf hf₁ hf₂ hh hh₁ hh₂

end KdV.Moment
