module
public import KdV.Control.QuadraticSmooth
public import KdV.Control.WeakLimit

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Topology ContDiff
namespace KdV
namespace LinearNeumannResponse

variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (F : LinearNeumannResponse hL hT)

def linearInputCLM : LinearInput L T →L[ℝ] EnergyBanach hL hT := F.data.coprod F.source

theorem linearInputCLM_apply (z : LinearInput L T) : F.linearInputCLM z = F.data z.1 + F.source z.2 := rfl

theorem forced_mild_iff (z : LinearInput L T) (Y : EnergyBanach hL hT) :
    Y = F.linearInputCLM z + F.duhamel Y Y ↔
      flattenProfile hT Y.val.1 0 = z.1.1 ∧
      ForcedWeak L T z.1 (z.2-energyProductCLM hL hT Y Y) (flattenProfile hT Y.val.1) := by
  refine Iff.trans ?_ (F.represents z.1 (z.2-energyProductCLM hL hT Y Y) Y)
  let q := energyProductCLM hL hT Y Y
  have HD : F.duhamel Y Y = -(F.source q) := (F.duhamel_apply Y Y).trans (F.source.map_neg q)
  have HS : F.source (z.2-q) = F.source z.2 - F.source q := F.source.map_sub z.2 q
  change Y = (F.data z.1+F.source z.2)+F.duhamel Y Y ↔ Y = F.data z.1+F.source (z.2-q)
  rw [HD,HS]
  have hE : (F.data z.1+F.source z.2)+ -(F.source q) = F.data z.1+(F.source z.2-F.source q) :=
    (add_assoc _ _ _).trans (congrArg (fun v => F.data z.1+v) (sub_eq_add_neg (F.source z.2) (F.source q)).symm)
  exact hE ▸ Iff.rfl

theorem duhamel_contracts : ‖F.duhamel‖ * F.solutionRadius ≤ 1/4 :=
  (mul_le_mul_of_nonneg_right F.duhamel_norm F.solutionRadius_pos.le).trans F.radius_contracts

theorem exists_forced_trajectory {z : LinearInput L T} (hz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius / 2) :
    ∃ Y : EnergyBanach hL hT, ‖Y‖ ≤ F.solutionRadius ∧ Y = F.linearInputCLM z + F.duhamel Y Y := by
  obtain ⟨Y,hY,he⟩ := exists_quadratic_solution F.duhamel (F.linearInputCLM z)
    F.solutionRadius_pos.le hz F.duhamel_contracts
  exact ⟨Y,hY,he.symm⟩

def forcedTrajectory (z : LinearInput L T) : EnergyBanach hL hT :=
  if h : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2 then (F.exists_forced_trajectory h).choose else 0

theorem forcedTrajectory_spec {z : LinearInput L T} (hz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) :
    ‖F.forcedTrajectory z‖ ≤ F.solutionRadius ∧
    F.forcedTrajectory z = F.linearInputCLM z + F.duhamel (F.forcedTrajectory z) (F.forcedTrajectory z) := by
  unfold forcedTrajectory; rw [dite_eq_left hz]; exact (F.exists_forced_trajectory hz).choose_spec

theorem forcedTrajectory_weak {z : LinearInput L T} (hz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) :
    let Y := F.forcedTrajectory z
    flattenProfile hT Y.val.1 0 = z.1.1 ∧ ForcedWeak L T z.1 (z.2-energyProductCLM hL hT Y Y)
      (flattenProfile hT Y.val.1) :=
  (F.forced_mild_iff z _).mp (F.forcedTrajectory_spec hz).2

theorem forcedTrajectory_unique {z : LinearInput L T} {Y : EnergyBanach hL hT}
    (hz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) (hR : ‖Y‖ ≤ F.solutionRadius)
    (hw : flattenProfile hT Y.val.1 0 = z.1.1 ∧ ForcedWeak L T z.1 (z.2-energyProductCLM hL hT Y Y)
        (flattenProfile hT Y.val.1)) : Y = F.forcedTrajectory z := by
  obtain ⟨hZ,hz'⟩ := F.forcedTrajectory_spec hz
  have hsum : ‖F.duhamel‖*(‖Y‖+‖F.forcedTrajectory z‖) ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hR hZ) (norm_nonneg F.duhamel), F.duhamel_contracts]
  have h := stable_quadratic_solution F.duhamel ((F.forced_mild_iff z Y).mpr hw) hz' hsum
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [sub_self,norm_zero,mul_zero] using h))

/-- A smooth parameter path of initial profiles, Neumann controls and distributed
sources induces a smooth path in the full energy Banach space. -/
theorem forcedTrajectory_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {p : X} {z : X → LinearInput L T} (hz : ContDiffAt ℝ n z p)
    (hsmall : ‖F.linearInputCLM (z p)‖ < F.solutionRadius/2) :
    ContDiffAt ℝ n (fun s => F.forcedTrajectory (z s)) p := by
  have hd := F.linearInputCLM.contDiff.contDiffAt.comp p hz
  apply quadratic_branch_contDiffAt F.duhamel hd F.duhamel_contracts
  have hev := hd.continuousAt.norm.eventually_lt (g := fun _ => F.solutionRadius/2) continuousAt_const hsmall
  filter_upwards [hev] with s hs
  exact ⟨(F.forcedTrajectory_spec hs.le).2,(F.forcedTrajectory_spec hs.le).1⟩

/-- For every solution family in the uniqueness ball of the forced weak PDE,
smoothness follows from its input path alone. -/
theorem forcedWeak_family_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {p : X} {z : X → LinearInput L T} {Y : X → EnergyBanach hL hT}
    (hz : ContDiffAt ℝ n z p)
    (hY : ∀ᶠ s in 𝓝 p, ‖Y s‖ ≤ F.solutionRadius ∧ flattenProfile hT (Y s).val.1 0 = (z s).1.1 ∧
      ForcedWeak L T (z s).1 ((z s).2-energyProductCLM hL hT (Y s) (Y s)) (flattenProfile hT (Y s).val.1)) :
    ContDiffAt ℝ n Y p := by
  apply quadratic_branch_contDiffAt F.duhamel (F.linearInputCLM.contDiff.contDiffAt.comp p hz) F.duhamel_contracts
  exact hY.mono fun s hs => ⟨(F.forced_mild_iff (z s) (Y s)).mpr hs.2,hs.1⟩

/-- Evaluating a translated weak-solution family at one time gives time
regularity of the concrete L²-valued trajectory there. -/
theorem timeProfile_contDiffAt_of_shift {n : WithTop ℕ∞} (τ : Icc (0:ℝ) T)
    {z : ℝ → LinearInput L T} {Y : ℝ → EnergyBanach hL hT} {y : ℝ → IntervalL2 L}
    (hz : ContDiffAt ℝ n z 0)
    (hY : ∀ᶠ s in 𝓝 0, ‖Y s‖ ≤ F.solutionRadius ∧ flattenProfile hT (Y s).val.1 0 = (z s).1.1 ∧
      ForcedWeak L T (z s).1 ((z s).2-energyProductCLM hL hT (Y s) (Y s)) (flattenProfile hT (Y s).val.1))
    (hshift : ∀ᶠ s in 𝓝 0, y (s+τ) = (Y s).val.1 τ) : ContDiffAt ℝ n y (τ : ℝ) := by
  have hE := (evalEnergy hL hT τ).contDiff.contDiffAt.comp 0 (F.forcedWeak_family_contDiffAt hz hY)
  have hy : ContDiffAt ℝ n (fun s : ℝ => y (s+τ)) 0 := hE.congr_of_eventuallyEq hshift
  have hsub : ContDiffAt ℝ n (fun t : ℝ => t-τ) τ := contDiffAt_id.sub contDiffAt_const
  have h := (show ContDiffAt ℝ n (fun s : ℝ => y (s+τ)) ((τ:ℝ)-τ) from (sub_self (τ:ℝ)).symm ▸ hy).comp (f := fun t : ℝ => t-τ) (τ:ℝ) hsub
  simpa only [Function.comp_def,sub_add_cancel] using h

end LinearNeumannResponse
end KdV
