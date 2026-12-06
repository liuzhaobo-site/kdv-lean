module

public import KdV.Spectrum.CriticalMode
public import KdV.Positivity.Boundary
public import KdV.Positivity.Affine
public import KdV.Paper.Obstruction
public import KdV.Positivity.Coercive
public import KdV.Moment.Weight

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace KdV

/-- A single scaled mode and normalized test state, valid on one fixed short interval. -/
structure ModeSetup (L : ℝ) where
  mode : ℝ → ℝ → ℝ
  isMode : Spectrum.IsCriticalMode L mode
  T₀ : ℝ
  time_pos : 0 < T₀
  time_le_one : T₀ ≤ 1
  direction : SmoothInput L
  state_ne : testState direction ≠ 0
  normalized : (∫ x in 0..L, direction x * mode 0 x) = 1
  left_positive : ∀ t ∈ Icc 0 T₀, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    0 < Positivity.boundaryForm (-Moment.weight L t 0) (1/L)
      (iteratedDeriv 2 (mode t) 0 + Moment.weight L t 0) a b
  right_positive : ∀ t ∈ Icc 0 T₀, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    0 < Positivity.boundaryForm (Moment.weight L t L) (-1/L)
      (-(iteratedDeriv 2 (mode t) L + Moment.weight L t L)) a b
  slope_pos : L^3/36 < ∫ x in 0..L, mode 0 x
  affine : ∀ a b : ℝ, (∫ x in 0..L,
    (iteratedDeriv 2 (mode 0) x/2 - Moment.weight L 0 x) * (a+b*x)^2) =
    L/6*a^2 + ((∫ x in 0..L, mode 0 x)-L^3/36)*b^2

theorem ModeSetup.affine_coercive {L : ℝ} (S : ModeSetup L) (hL : 0 < L) :
    ∃ c > 0, ∀ a b : ℝ, c * (∫ x in 0..L, (a+b*x)^2) ≤
      ∫ x in 0..L, (iteratedDeriv 2 (S.mode 0) x/2 - Moment.weight L 0 x) * (a+b*x)^2 := by
  obtain ⟨c,hc,hq⟩ := Positivity.affine_norm_coercive hL S.slope_pos
  exact ⟨c, hc, fun a b => (S.affine a b).symm ▸ hq a b⟩

/-- The complete endpoint bracket of the moment derivative on the common time interval. -/
theorem ModeSetup.boundary_nonneg {L : ℝ} (S : ModeSetup L) {t : ℝ} (ht : t ∈ Icc 0 S.T₀)
    (a b u v : ℝ) :
    0 ≤ (Moment.weight L t L * u^2 - (2/L)*u*v -
          (iteratedDeriv 2 (S.mode t) L + Moment.weight L t L)*v^2) -
        (Moment.weight L t 0 * a^2 - (2/L)*a*b -
          (iteratedDeriv 2 (S.mode t) 0 + Moment.weight L t 0)*b^2) := by
  have nonneg {A B C : ℝ} (h : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      0 < Positivity.boundaryForm A B C x y) (x y : ℝ) : 0 ≤ Positivity.boundaryForm A B C x y := by
    by_cases H : x ≠ 0 ∨ y ≠ 0
    · exact (h x y H).le
    · push Not at H; simp [Positivity.boundaryForm, H.1, H.2]
  have H := add_nonneg (nonneg (S.left_positive t ht) a b) (nonneg (S.right_positive t ht) u v)
  unfold Positivity.boundaryForm at H
  convert H using 1; ring

/-- Connect the *same* time and test state to the energy-solution assembly. -/
theorem ModeSetup.obstruction_of_estimates {L η r C : ℝ} (S : ModeSetup L) (hη : 0 < η)
    (hr : 0 < r) (hC : 0 < C) (H : RayEstimates L S.T₀ η r C S.direction) :
    ObstructionAt L :=
  obstruction_of_rayEstimates S.time_pos hη hr hC S.state_ne H

end KdV
