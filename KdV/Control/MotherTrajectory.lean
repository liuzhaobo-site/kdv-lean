module

public import KdV.Control.MotherControl
public import KdV.Control.ShiftedTrajectory

@[expose] public section
noncomputable section
namespace KdV
open Set Filter
open scoped ContDiff Topology

/-- The zero-initial unit-time datum with the original Neumann control at
time `1/2` and with the same translation of the prepared interior force. -/
def motherInput {L T : ℝ} (g : SmoothInput T) (Q : ℝ → IntervalL2 L)
    (cQ : Continuous Q) : ℝ → LinearInput L 1 :=
  shiftedInput (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ

theorem LinearNeumannResponse.motherTrajectory_family {L T : ℝ} (hc : Critical L)
    (hL : 0 < L) (F : LinearNeumannResponse hL.le (show (0:ℝ) ≤ 1 by norm_num))
    (hT : T ≤ 1/4) (g : SmoothInput T) (Q : ℝ → IntervalL2 L) (cQ : ContDiff ℝ 2 Q)
    (q0 : ∀ t ≤ 1/4, Q t = 0)
    (small : ‖F.linearInputCLM (motherInput g Q cQ.continuous 0)‖ < F.solutionRadius/2) :
    let Y := fun s => F.forcedTrajectory (motherInput g Q cQ.continuous s)
    ContDiffAt ℝ 2 Y 0 ∧ ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc (1/2) (1/2+T),
      energyCurve (Y s) τ = energyCurve (Y 0) (τ+s) := by
  have cg : ContDiff ℝ (2:ℕ) (motherControl g) := (motherControl_smooth g).of_le (by simp)
  exact F.shiftedTrajectory_translation hc hL (by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ)<1/4 by norm_num) 2 cg cQ (fun t ht => motherControl_before g (by linarith)) q0 small

/-- The strict center bound also ensures that all nearby parameter values give
actual weak solutions in the uniqueness ball with the exact translated data. -/
theorem LinearNeumannResponse.motherTrajectory_eventually_weak {L T : ℝ} {hL : 0 ≤ L}
    (F : LinearNeumannResponse hL (show (0:ℝ) ≤ 1 by norm_num)) (g : SmoothInput T)
    (Q : ℝ → IntervalL2 L) (cQ : ContDiff ℝ 2 Q)
    (small : ‖F.linearInputCLM (motherInput g Q cQ.continuous 0)‖ < F.solutionRadius/2) :
    let z := motherInput g Q cQ.continuous
    let Y := fun s => F.forcedTrajectory (z s)
    ∀ᶠ s in 𝓝 0, ‖F.linearInputCLM (z s)‖ < F.solutionRadius/2 ∧ ‖Y s‖ ≤ F.solutionRadius ∧
      energyCurve (Y s) 0 = 0 ∧ ForcedWeak L 1 (z s).1
        ((z s).2 - energyProductCLM hL (by norm_num) (Y s) (Y s)) (energyCurve (Y s)) := by
  let z := motherInput g Q cQ.continuous
  have cg : ContDiff ℝ (2:ℕ) (motherControl g) := (motherControl_smooth g).of_le (by simp)
  have cz : Continuous z := (shiftedInput_contDiff (by norm_num) 2 cg cQ).continuous
  have e := (F.linearInputCLM.continuous.comp cz).norm.continuousAt.eventually_lt_const small
  exact e.mono fun s hs => ⟨hs,(F.forcedTrajectory_spec hs.le).1,(F.forcedTrajectory_weak hs.le).1,
    (F.forcedTrajectory_weak hs.le).2⟩

end KdV
