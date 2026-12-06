module
public import KdV.Control.ManufacturedEnergy
public import KdV.Control.ForcedPrefix
public import KdV.Control.TranslatedData

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace KdV

theorem classicalEnergyPair_zero {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx))
    (h₀ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, W.val t x = 0 ∧ W.dx t x = 0) :
    classicalEnergyPair hL hT W hX = 0 := by
  have hz (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
      (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, f t x = 0) : trajectoryProfile (T := T) hL f hf = 0 := by
    apply ContinuousMap.ext; intro t; apply Lp.ext
    filter_upwards [fieldState_ae hL _ hf t,Lp.coeFn_zero ℝ 2 (intervalMeasure L),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x he hz hm
    exact he.trans ((h t t.property x (Ioo_subset_Icc_self hm)).trans hz.symm)
  have hv := hz W.val W.cont (fun t ht x hx => (h₀ t ht x hx).1)
  have hg := hz W.dx hX (fun t ht x hx => (h₀ t ht x hx).2)
  simp only [classicalEnergyPair,hv,hg,map_zero]; rfl

/-- A jointly continuous preparation and its spatial derivative vanish in
energy norm with their amplitude, when the zero-amplitude field is zero. -/
theorem classicalEnergyPair_small_amplitude {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (W : ℝ → Moment.ClassicalField L) (hX : ∀ a, Continuous (Function.uncurry (W a).dx))
    (hv : Continuous (fun p : (ℝ×ℝ)×ℝ => (W p.1.1).val p.1.2 p.2))
    (hg : Continuous (fun p : (ℝ×ℝ)×ℝ => (W p.1.1).dx p.1.2 p.2))
    (h₀ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, (W 0).val t x = 0 ∧ (W 0).dx t x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℝ), ‖classicalEnergyPair hL hT (W a) (hX a)‖ < ε := by
  have e := classicalEnergyPair_zero hL hT (W 0) (hX 0) h₀
  apply (classicalEnergyPair_family_cont hL hT W hX hv hg).continuousAt.norm.eventually_lt (g := fun _ => ε)
    continuousAt_const
  simpa only [e,norm_zero] using hε

/-- Matching only the prescribed data on a time prefix makes the true solution
agree there with the explicitly manufactured scalar field, up to the joining
time, including equality of the gradients on the open prefix. -/
theorem LinearNeumannResponse.prepared_prefix_agreement {L T r : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (F : LinearNeumannResponse hL.le hT.le) (hr : r ∈ Icc 0 T) (z w : LinearInput L T)
    (W : Moment.ClassicalField L) (hX : Continuous (Function.uncurry W.dx))
    (bc : ∀ t ∈ Icc 0 T, W.val t 0 = 0 ∧ W.val t L = 0) (f : ℝ → ℝ → ℝ)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, W.dt t x+W.dx t x+W.dxxx t x+W.val t x*W.dx t x=f t x)
    (wi : ⇑w.1.1 =ᵐ[intervalMeasure L] W.val 0)
    (wu : ⇑w.1.2 =ᵐ[intervalMeasure T] fun t => W.dx t L)
    (wq : ∀ᵐ t ∂intervalMeasure T, ⇑(w.2 t) =ᵐ[intervalMeasure L] f t)
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2)
    (bW : ‖classicalEnergyPair hL.le hT.le W hX‖ ≤ F.solutionRadius)
    (bz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) :
    EqOn (flattenProfile hT.le (F.forcedTrajectory z).val.1) (fieldState hL.le W.val W.cont) (Icc 0 r) ∧
      beforeTime r (F.forcedTrajectory z).val.2 = beforeTime r (classicalEnergyPair hL.le hT.le W hX).2 := by
  have hW := F.classical_energy_mild hL hT W hX bc f w hpde wi wu wq
  obtain ⟨hV,hG⟩ := F.forced_prefix_unique (hL := hL) (hT := hT) hc hr hi hu hq
    (F.forcedTrajectory_spec bz).2 hW (F.forcedTrajectory_spec bz).1 bW
  refine ⟨fun t ht => (hV ht).trans (classicalEnergyState_val hL hT.le W hX bc
    (Icc_subset_Icc_right hr.2 ht)),hG⟩

/-- The concrete path of zero-initial inputs for a common temporal shift of the
Neumann function and of the Bochner-valued interior force. -/
def shiftedInput {L T : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ) (q : ℝ → IntervalL2 L)
    (hu : Continuous u) (hq : Continuous q) (s : ℝ) : LinearInput L T :=
  ((0,shiftedLp hT 2 u hu s),shiftedLp hT 1 q hq s)

theorem shiftedInput_contDiff {L T : ℝ} (hT : 0 ≤ T) (n : ℕ) {u : ℝ → ℝ} {q : ℝ → IntervalL2 L}
    (hu : ContDiff ℝ n u) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (shiftedInput hT u q hu.continuous hq.continuous) :=
  (contDiff_const.prodMk (shiftedLp_contDiff hT 2 n hu)).prodMk (shiftedLp_contDiff hT 1 n hq)

theorem LinearNeumannResponse.shiftedTrajectory_contDiffAt {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
    (F : LinearNeumannResponse hL hT) (n : ℕ) {u : ℝ → ℝ} {q : ℝ → IntervalL2 L}
    (hu : ContDiff ℝ n u) (hq : ContDiff ℝ n q)
    (small : ‖F.linearInputCLM (shiftedInput hT u q hu.continuous hq.continuous 0)‖ < F.solutionRadius/2) :
    ContDiffAt ℝ n (fun s => F.forcedTrajectory (shiftedInput hT u q hu.continuous hq.continuous s)) 0 :=
  F.forcedTrajectory_contDiffAt (shiftedInput_contDiff hT n hu hq).contDiffAt small

end KdV
