module

public import KdV.Estimates.SmoothMoment
public import KdV.Paper.ModeSetup
public import KdV.Control.SmallData
@[expose] public section

open Set MeasureTheory
namespace KdV

/-- Uniform small-data energy well-posedness on subintervals of [0,1].
Agreement is required only on the physical time segment. -/
structure SmallEnergyFlow (L : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  K : ℝ
  K_nonneg : 0 ≤ K
  solve : (T : ℝ) → IntervalL2 L → IntervalL2 T → ℝ → IntervalL2 L
  solves : ∀ T ∈ Ioc 0 1, ∀ x u, ‖x‖ + ‖u‖ < radius → EnergySolution L T x u (solve T x u)
  unique : ∀ T ∈ Ioc 0 1, ∀ x u, ‖x‖ + ‖u‖ < radius → ∀ y,
    EnergySolution L T x u y → EqOn y (solve T x u) (Icc 0 T)
  bounded : ∀ T ∈ Ioc 0 1, ∀ x u, ‖x‖ + ‖u‖ < radius → ∀ t ∈ Icc 0 T,
    ‖solve T x u t‖ ≤ K*(‖x‖+‖u‖)
  continuous_terminal : ∀ T ∈ Ioc 0 1, ∀ x,
    ContinuousOn (fun u => solve T x u T) {u | ‖x‖ + ‖u‖ < radius}

/-- Classical realization of smooth inputs and existence of a regular Lax lift.
All initial, terminal and nonlinear equations are spelled out in LiftData. -/
def SmoothRealization {L : ℝ} (F : SmallEnergyFlow L) (S : ModeSetup L) : Prop :=
  ∀ T ∈ Ioc 0 S.T₀, ∀ ρ : ℝ, 0 < ρ → ∀ u ∈ smoothSubspace T,
    ‖ρ • testState S.direction‖ + ‖u‖ < F.radius →
    ∃ (Z : Moment.ClassicalField L) (y : ℝ → ℝ → ℝ),
      Estimates.LiftData S T ρ Z y ∧
      ∀ t ∈ Icc 0 T, y t =ᵐ[intervalMeasure L] F.solve T (ρ • testState S.direction) u t

theorem obstruction_of_flow_and_lift {L : ℝ} (hL : 0 < L) (F : SmallEnergyFlow L)
    (S : ModeSetup L) (hlift : SmoothRealization F S) : ObstructionAt L := by
  obtain ⟨r, δ, C, hr, hδ, hC, hm⟩ := Estimates.smooth_moment hL S
  let N := ‖testState S.direction‖
  obtain ⟨r₁, η₁, hr₁, hη₁, hd⟩ := uniform_small_radii (K := 1) (N := N)
    zero_le_one (norm_nonneg _) F.radius_pos
  obtain ⟨r₂, η₂, hr₂, hη₂, hb⟩ := uniform_small_radii F.K_nonneg (norm_nonneg (testState S.direction)) hδ
  let r₀ := min r (min r₁ r₂)
  let η := min η₁ η₂
  have hrad : ∀ ρ ∈ Ioo 0 r₀, ∀ {T} (u : IntervalL2 T), ‖u‖ < η →
      ‖ρ • testState S.direction‖ + ‖u‖ < F.radius ∧
      F.K*(‖ρ • testState S.direction‖ + ‖u‖) < δ := by
    intro ρ hρ T u hu
    have hr' := hρ.2.trans_le (min_le_right r (min r₁ r₂))
    have h₁ := hd ρ ‖u‖ (hr'.trans_le (min_le_left ..)) (hu.trans_le (min_le_left ..))
    have h₂ := hb ρ ‖u‖ (hr'.trans_le (min_le_right ..)) (hu.trans_le (min_le_right ..))
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hρ.1, N] using And.intro h₁ h₂
  apply obstruction_of_rayEstimates (ψ := S.direction) S.time_pos (lt_min hη₁ hη₂)
    (lt_min hr (lt_min hr₁ hr₂)) hC S.state_ne
  refine { endpoint := fun T ρ u => F.solve T (ρ • testState S.direction) u T
           exists_solution := ?_, compatible := ?_, endpoint_cont := ?_, smooth_moment := ?_ }
  · intro T hT ht ρ hρ hr' u hu
    exact ⟨_, F.solves T ⟨hT,ht.trans S.time_le_one⟩ _ u (hrad ρ ⟨hρ,hr'⟩ u hu).1⟩
  · intro T hT ht ρ hρ hr' u hu y hy
    exact F.unique T ⟨hT,ht.trans S.time_le_one⟩ _ u (hrad ρ ⟨hρ,hr'⟩ u hu).1 y hy ⟨hT.le,le_rfl⟩
  · intro T hT ht ρ hρ hr'
    exact (F.continuous_terminal T ⟨hT,ht.trans S.time_le_one⟩ _).mono
      (fun u hu => (hrad ρ ⟨hρ,hr'⟩ u hu).1)
  · intro T hT ht ρ hρ hr' u hs hu
    obtain ⟨hadm, hsmall⟩ := hrad ρ ⟨hρ,hr'⟩ u hu
    obtain ⟨Z,y,hy,he⟩ := hlift T ⟨hT,ht⟩ ρ hρ u hs hadm
    have hn := fun t (ht' : t ∈ Icc 0 T) => Estimates.spatialL2_eq_norm hL.le _ (he t ht')
    obtain ⟨J,d,ha,hb',hc,hi,hf⟩ := hm T ⟨hT.le,ht⟩ ρ
      ⟨hρ,hr'.trans_le (min_le_left ..)⟩ Z y hy (by
        intro t ht'
        rw [hn t ht']
        exact (F.bounded T ⟨hT, ht.trans S.time_le_one⟩ _ u hadm t ht').trans hsmall.le)
    exact ⟨J,d,ha,hb',hc,hi, by simpa [hn T ⟨hT.le,le_rfl⟩] using hf⟩

theorem main_of_analytic_inputs
    (H : ∀ L, Critical L → ∃ (F : SmallEnergyFlow L), ∀ S, SmoothRealization F S) : Theorem11 := by
  intro L crit
  obtain ⟨F, hF⟩ := H L crit
  obtain ⟨S⟩ := modeSetup_of_critical crit
  obtain ⟨k,l,hk,_,_,rfl⟩ := crit
  exact obstruction_of_flow_and_lift (Spectrum.length_pos hk) F S (hF S)

end KdV
