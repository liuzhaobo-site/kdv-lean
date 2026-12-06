module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace KdV

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U]

def LocallyNull (reach : X → U → X → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ < δ →
    ∃ u : U, ‖u‖ < η ∧ reach x u 0

def LocallyExact (reach : X → U → X → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x z : X, ‖x‖ < δ → ‖z‖ < δ →
    ∃ u : U, ‖u‖ < η ∧ reach x u z

omit [NormedSpace ℝ X] in
theorem null_of_exact {reach : X → U → X → Prop} (h : LocallyExact reach) :
    LocallyNull reach := by
  intro η hη
  obtain ⟨δ, hδ, hz⟩ := h η hη
  exact ⟨δ, hδ, fun x hx => hz x 0 hx (by simpa using hδ)⟩

/-- The control radius stays fixed while the test initial state is made arbitrarily small. -/
theorem not_locallyNull_of_ray {reach : X → U → X → Prop}
    {η r c : ℝ} (hη : 0 < η) (hr : 0 < r) (hc : 0 < c) (ψ : X)
    (hb : ∀ ρ, 0 < ρ → ρ < r → ∀ u : U, ‖u‖ < η →
      ∀ z, reach (ρ • ψ) u z → c * ρ ≤ ‖z‖) : ¬ LocallyNull reach := by
  intro hn
  obtain ⟨δ, hδ, hreach⟩ := hn η hη
  let ρ := min r (δ / (‖ψ‖+1)) / 2
  have hpos : 0 < min r (δ / (‖ψ‖+1)) := lt_min hr (by positivity)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have h₁ : ρ < r := by dsimp [ρ]; linarith [min_le_left r (δ / (‖ψ‖+1))]
  have h₂ : ρ < δ / (‖ψ‖+1) := by
    dsimp [ρ]; linarith [min_le_right r (δ / (‖ψ‖+1))]
  have hinit : ‖ρ • ψ‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have := (lt_div_iff₀ (by positivity : 0 < ‖ψ‖+1)).mp h₂
    linarith
  obtain ⟨u, hu, hz⟩ := hreach _ hinit
  have hbad := hb ρ hρ h₁ u hu 0 hz
  rw [norm_zero] at hbad
  exact (not_lt_of_ge hbad) (mul_pos hc hρ)

theorem control_pullback {V : Type*} [NormedAddCommGroup V]
    {U : Type*} [NormedAddCommGroup U] (incl : V → U) (contract : ∀ v, ‖incl v‖ ≤ ‖v‖)
    {η : ℝ} {P : U → Prop} (h : ∀ u : U, ‖u‖ < η → P u)
    (v : V) (hv : ‖v‖ < η) : P (incl v) :=
  h (incl v) (lt_of_le_of_lt (contract v) hv)

theorem least_nonnegative_order {fails : ℝ → Prop} (h : ∀ s, 0 ≤ s → fails s) :
    IsLeast {s : ℝ | 0 ≤ s ∧ fails s} 0 :=
  ⟨⟨le_rfl, h 0 le_rfl⟩, fun _ hs => hs.1⟩

end KdV
