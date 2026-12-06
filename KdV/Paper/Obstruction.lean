module

public import KdV.Control.Closure
public import KdV.Control.WeakEquation
public import KdV.Control.EndpointLogic
public import KdV.Spectrum.Length
public import KdV.Estimates.Terminal
public import KdV.Estimates.Monotone
@[expose] public section

open Set
namespace KdV

def Critical (L : ℝ) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ (2*k+l) % 3 ≠ 0 ∧ L = Spectrum.length k l

noncomputable abbrev testState {L : ℝ} (ψ : SmoothInput L) : IntervalL2 L :=
  (smooth_memLp ψ).toLp

def EnergyReach (L T : ℝ) (x : IntervalL2 L) (u : IntervalL2 T) (z : IntervalL2 L) : Prop :=
  ∃ y, EnergySolution L T x u y ∧ y T = z

/-- Quantifiers of v35 Theorem 1.1; existence of a solution is explicit. -/
def ObstructionAt (L : ℝ) : Prop :=
  ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
  ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ T, 0 < T → T ≤ T₀ →
  ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
    (∃ y, EnergySolution L T (ρ • testState ψ) u y) ∧
    ∀ y, EnergySolution L T (ρ • testState ψ) u y → c*ρ ≤ ‖y T‖

def Theorem11 : Prop := ∀ L, Critical L → ObstructionAt L

/-- The analytic interface still needed along each fixed smooth ray.
It requires actual energy solutions, their single-valued terminal map and
a classical moment with derivative and endpoint estimates for smooth inputs. -/
structure RayEstimates (L T₀ η r C : ℝ) (ψ : SmoothInput L) where
  endpoint : (T ρ : ℝ) → IntervalL2 T → IntervalL2 L
  exists_solution : ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r →
    ∀ u : IntervalL2 T, ‖u‖ < η → ∃ y, EnergySolution L T (ρ • testState ψ) u y
  compatible : ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r →
    ∀ u : IntervalL2 T, ‖u‖ < η → ∀ y, EnergySolution L T (ρ • testState ψ) u y →
      y T = endpoint T ρ u
  endpoint_cont : ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r →
    ContinuousOn (endpoint T ρ) {u | ‖u‖ < η}
  smooth_moment : ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r →
    ∀ u ∈ smoothSubspace T, ‖u‖ < η → ∃ J dJ : ℝ → ℝ,
      ContinuousOn J (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, HasDerivAt J (dJ t) t) ∧
      (∀ t ∈ Ioo 0 T, 0 ≤ dJ t) ∧ 5*ρ ≤ J 0 ∧ J T ≤ C*‖endpoint T ρ u‖

theorem obstruction_of_rayEstimates {L T₀ η r C : ℝ} {ψ : SmoothInput L}
    (hT₀ : 0 < T₀) (hη : 0 < η) (hr : 0 < r) (hC : 0 < C) (hψ : testState ψ ≠ 0)
    (H : RayEstimates L T₀ η r C ψ) : ObstructionAt L := by
  refine ⟨T₀, η, r, 5/C, hT₀, hη, hr, by positivity, ψ, hψ, ?_⟩
  intro T hT hT' ρ hρ hρ' u hu
  refine ⟨H.exists_solution T hT hT' ρ hρ hρ' u hu, ?_⟩
  intro y hy
  rw [H.compatible T hT hT' ρ hρ hρ' u hu y hy]
  apply lowerBound_of_smooth (H.endpoint_cont T hT hT' ρ hρ hρ') _ hu
  intro v hv hvη
  obtain ⟨J, dJ, hcont, hderiv, hmono, hstart, hend⟩ :=
    H.smooth_moment T hT hT' ρ hρ hρ' v hv hvη
  exact Estimates.terminal_lower_bound hC hstart
    (Estimates.moment_endpoint hT.le hcont hderiv hmono) hend

theorem failure_of_obstruction {L : ℝ} (H : ObstructionAt L) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, 0 < T → T ≤ T₀ →
      ¬ LocallyNull (EnergyReach L T) ∧ ¬ LocallyExact (EnergyReach L T) := by
  obtain ⟨T₀, η, r, c, hT₀, hη, hr, hc, ψ, _, h⟩ := H
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hT'
  have hn : ¬ LocallyNull (EnergyReach L T) := by
    apply not_locallyNull_of_ray hη hr hc (testState ψ)
    rintro ρ hρ hρ' u hu z ⟨y, hy, rfl⟩
    exact (h T hT hT' ρ hρ hρ' u hu).2 y hy
  exact ⟨hn, fun he => hn (null_of_exact he)⟩

end KdV
