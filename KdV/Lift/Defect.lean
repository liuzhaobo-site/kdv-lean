module
public import KdV.Lift.Compatibility
public import KdV.Lift.Uniqueness

@[expose] public section
namespace KdV.Lift

open Set

/-- The temporal Lax defect vanishes on the whole spatial segment.
Inputs are the ordinary spatial/time jet data of a smooth spatial lift,
its mixed equation and the two left boundary equations. -/
theorem defect_vanishes {L : ℝ} {u u₁ u₂ y y₁ y₂ y₃ z z₁ z₂ z₃ yt : ℝ → ℝ}
    (dy : ∀ x ∈ Icc 0 L, HasDerivAt y (y₁ x) x ∧ HasDerivAt y₁ (y₂ x) x ∧
      HasDerivAt y₂ (y₃ x) x)
    (dz : ∀ x ∈ Icc 0 L, HasDerivAt z (z₁ x) x ∧ HasDerivAt z₁ (z₂ x) x ∧
      HasDerivAt z₂ (z₃ x) x)
    (du : ∀ x ∈ Icc 0 L, HasDerivAt u (u₁ x) x ∧ HasDerivAt u₁ (u₂ x) x)
    (space : ∀ x ∈ Icc 0 L, z₂ x = (1-z x/6)*y x ∧
      z₃ x = (1-z x/6)*y₁ x-z₁ x*y x/6)
    (mixed : ∀ x ∈ Icc 0 L, u₂ x = (1-z x/6)*yt x-u x*y x/6)
    (kdv : ∀ x ∈ Icc 0 L, yt x+y₁ x+y₃ x+y x*y₁ x=0)
    (left₀ : defect u y z z₁ y₁ 0 = 0)
    (left₁ : defectX u₁ y z y₁ z₁ y₂ z₂ 0 = 0) :
    ∀ x ∈ Icc 0 L, defect u y z z₁ y₁ x = 0 := by
  have hc : ContinuousOn (fun x => -(y x/6)) (Icc 0 L) := by
    have hcont : ContinuousOn y (Icc 0 L) :=
      fun x hx => (dy x hx).1.continuousAt.continuousWithinAt
    fun_prop
  apply zero_cauchy_unique hc _ _ left₀ left₁
  · intro x hx
    exact defect_derivative (du x hx).1 (dy x hx).1 (dz x hx).1 (dy x hx).2.1 (dz x hx).2.1
  · intro x hx
    have hs := compatibility_identity _ _ _ _ _ (y₃ x) _ _ _ _ (space x hx).1
      (space x hx).2 (mixed x hx)
    rw [kdv x hx, mul_zero] at hs
    convert defect_second_derivative (du x hx).2 (dy x hx).1 (dz x hx).1 (dy x hx).2.1
      (dz x hx).2.1 (dy x hx).2.2 (dz x hx).2.2 using 1
    unfold defect
    linarith

end KdV.Lift
