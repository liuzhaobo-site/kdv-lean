module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Spatial compatibility of the Lax equations (v35, Step 2).
At a fixed time, `u` denotes the slice of ∂ₜz. Subscripts are represented by
derivative witnesses, so all product rules below are analytic statements on ℝ.
-/
namespace KdV.Lift

noncomputable def defect (u y z z₁ y₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x + (1 + y x / 3) * z₁ x + (1 - z x / 6) * y₁ x

noncomputable def defectX (u₁ y z y₁ z₁ y₂ z₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₁ x + (1 + y x / 3) * z₂ x + y₁ x * z₁ x / 6 + (1 - z x / 6) * y₂ x

theorem spatial_relation_derivative {y z : ℝ → ℝ} {x y₁ z₁ : ℝ}
    (hy : HasDerivAt y y₁ x) (hz : HasDerivAt z z₁ x) :
    HasDerivAt (fun q => (1 - z q / 6) * y q)
      ((1 - z x / 6) * y₁ - z₁ * y x / 6) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).sub (hz.div_const 6)).mul hy) using 1
  simp only [Pi.sub_apply]
  ring

theorem defect_derivative {u y z z₁ y₁ u₁ y₂ z₂ : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (u₁ x) x) (hy : HasDerivAt y (y₁ x) x)
    (hz : HasDerivAt z (z₁ x) x) (hy₁ : HasDerivAt y₁ (y₂ x) x)
    (hz₁ : HasDerivAt z₁ (z₂ x) x) :
    HasDerivAt (defect u y z z₁ y₁) (defectX u₁ y z y₁ z₁ y₂ z₂ x) x := by
  unfold defect defectX
  convert (hu.add (((hasDerivAt_const x (1 : ℝ)).add (hy.div_const 3)).mul hz₁)).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hz.div_const 6)).mul hy₁) using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem defect_second_derivative {u₁ y z y₁ z₁ y₂ z₂ : ℝ → ℝ} {x u₂ y₃ z₃ : ℝ}
    (hu : HasDerivAt u₁ u₂ x) (hy : HasDerivAt y (y₁ x) x)
    (hz : HasDerivAt z (z₁ x) x) (hy₁ : HasDerivAt y₁ (y₂ x) x)
    (hz₁ : HasDerivAt z₁ (z₂ x) x) (hy₂ : HasDerivAt y₂ y₃ x)
    (hz₂ : HasDerivAt z₂ z₃ x) :
    HasDerivAt (defectX u₁ y z y₁ z₁ y₂ z₂)
      (u₂ + (1 + y x / 3) * z₃ + y₁ x * z₂ x / 2 + (1 - z x / 6) * y₃) x := by
  unfold defectX
  convert (((hu.add (((hasDerivAt_const x (1 : ℝ)).add (hy.div_const 3)).mul hz₂)).add
    ((hy₁.mul hz₁).div_const 6)).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hz.div_const 6)).mul hy₂)) using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The mixed derivative u₂ is ∂ₓ²∂ₜz. The hypothesis `ht` is the differentiated
spatial lift equation, with the order of the partial derivatives exchanged. -/
theorem compatibility_identity (u y z y₁ z₁ y₃ z₂ z₃ u₂ yt : ℝ)
    (h₂ : z₂ = (1 - z / 6) * y)
    (h₃ : z₃ = (1 - z / 6) * y₁ - z₁ * y / 6)
    (ht : u₂ = (1 - z / 6) * yt - u * y / 6) :
    (u₂ + (1 + y / 3) * z₃ + y₁ * z₂ / 2 + (1 - z / 6) * y₃) +
      y / 6 * (u + (1 + y / 3) * z₁ + (1 - z / 6) * y₁) =
        (1 - z / 6) * (yt + y₁ + y₃ + y * y₁) := by
  rw [h₂, h₃, ht]
  ring

/-- The boundary temporal equations at x=0 imply the defect Cauchy data vanish. -/
theorem zero_left_cauchy (u u₁ z z₁ y₁ y₂ : ℝ)
    (ht : u = -z₁ - (1 - z / 6) * y₁)
    (ht₁ : u₁ = -(y₁ * z₁ / 6) - (1 - z / 6) * y₂) :
    u + (1 + (0 : ℝ) / 3) * z₁ + (1 - z / 6) * y₁ = 0 ∧
      u₁ + (1 + (0 : ℝ) / 3) * 0 + y₁ * z₁ / 6 + (1 - z / 6) * y₂ = 0 := by
  rw [ht, ht₁]
  constructor <;> ring

end KdV.Lift
