module

public import KdV.Paper.Obstruction
public import KdV.Control.RestrictionNorm
@[expose] public section

namespace KdV

/-- The domain X has its graph norm; j is its inclusion in L². The control
cost is the infimum over full-line Fourier-weighted extensions. -/
def StrongNull {L : ℝ} (T s : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (j : X →L[ℝ] IntervalL2 L) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ < δ →
    ∃ u : IntervalL2 T, (extensionNorms s u).Nonempty ∧ restrictionNorm s u < η ∧
    EnergyReach L T (j x) u 0

def StrongExact {L : ℝ} (T s : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (j : X →L[ℝ] IntervalL2 L) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x z : X, ‖x‖ < δ → ‖z‖ < δ →
    ∃ u : IntervalL2 T, (extensionNorms s u).Nonempty ∧ restrictionNorm s u < η ∧
    EnergyReach L T (j x) u (j z)

theorem strongNull_of_strongExact {L T s : ℝ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (j : X →L[ℝ] IntervalL2 L) (h : StrongExact T s j) : StrongNull T s j := by
  intro η hη
  obtain ⟨δ, hδ, hreach⟩ := h η hη
  refine ⟨δ, hδ, fun x hx => ?_⟩
  simpa using hreach x 0 hx (by simpa using hδ)

/-- Uniform T₀ across all s. To specialize X to the paper's fractional
operator domain, one still needs its inclusion j and membership of test functions. -/
theorem strong_failure_of_obstruction {L : ℝ} (H : ObstructionAt L) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, 0 < T → T ≤ T₀ → ∀ s : ℝ, 0 ≤ s →
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : X →L[ℝ] IntervalL2 L),
      (∀ ψ : SmoothInput L, ∃ v, j v = testState ψ) →
      ¬ StrongNull T s j ∧ ¬ StrongExact T s j := by
  obtain ⟨T₀, η, r, c, hT₀, hη, hr, hc, ψ, _, h⟩ := H
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hT' s hs X _ _ j hdom
  obtain ⟨v, hv⟩ := hdom ψ
  let reach : X → IntervalL2 T → X → Prop := fun x u z => z = 0 ∧ EnergyReach L T (j x) u 0
  have hn : ¬ LocallyNull reach := by
    apply not_locallyNull_of_ray hη hr hc v
    rintro ρ hρ hρ' u hu z ⟨rfl, y, hy, hz⟩
    rw [map_smul, hv] at hy
    have hb := (h T hT hT' ρ hρ hρ' u hu).2 y hy
    simpa [hz] using hb
  have hstrong : ¬ StrongNull T s j := by
    intro hsn
    apply hn
    intro η' hη'
    obtain ⟨δ, hδ, hx⟩ := hsn η' hη'
    refine ⟨δ, hδ, ?_⟩
    intro x hxδ
    obtain ⟨u, hext, hnorm, hreach⟩ := hx x hxδ
    exact ⟨u, lt_of_le_of_lt (norm_le_restrictionNorm hs u hext) hnorm, rfl, hreach⟩
  exact ⟨hstrong, fun he => hstrong (strongNull_of_strongExact j he)⟩

end KdV
