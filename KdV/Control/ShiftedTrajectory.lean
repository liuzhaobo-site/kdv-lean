module

public import KdV.Control.PreparedTrajectory
public import KdV.Control.LocalTranslation
public import KdV.Control.EnergyTimeRegularity

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter
open scoped ContDiff Topology

/-- On a common interior time segment, the smooth parameter branch from the
concrete translated profiles agrees with ordinary translation in time. Only
the strict bound at the unshifted datum is required. -/
theorem LinearNeumannResponse.shiftedTrajectory_translation {L S a b ε : ℝ}
    (hc : Critical L) (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le)
    (ha : 0<a) (hb : b<S) (hε : 0<ε) (n : ℕ) {u : ℝ → ℝ} {q : ℝ → IntervalL2 L}
    (hu : ContDiff ℝ n u) (hq : ContDiff ℝ n q) (u0 : ∀ t ≤ ε, u t=0) (q0 : ∀ t ≤ ε, q t=0)
    (small : ‖F.linearInputCLM (shiftedInput hS.le u q hu.continuous hq.continuous 0)‖ < F.solutionRadius/2) :
    let Y := fun s => F.forcedTrajectory (shiftedInput hS.le u q hu.continuous hq.continuous s)
    ContDiffAt ℝ n Y 0 ∧ ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc a b,
      energyCurve (Y s) τ = energyCurve (Y 0) (τ+s) := by
  let z := shiftedInput hS.le u q hu.continuous hq.continuous
  have cz : Continuous z := (shiftedInput_contDiff hS.le n hu hq).continuous
  have bound : ∀ᶠ s in 𝓝 0, ‖F.linearInputCLM (z s)‖ ≤ F.solutionRadius/2 :=
    ((F.linearInputCLM.continuous.comp cz).norm.continuousAt.eventually_lt_const small).mono (fun _ h => h.le)
  refine ⟨F.shiftedTrajectory_contDiffAt n hu hq small,?_⟩
  exact F.forcedTrajectory_local_translation hc hL hS ha hb hε z u q u0 q0 bound
    (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun s => shiftedLp_ae hS.le 2 u hu.continuous s))
    (Eventually.of_forall (fun s => shiftedLp_ae hS.le 1 q hq.continuous s))

end KdV
