module
public import KdV.Control.PreparedTraces
public import KdV.Control.PreparedTrajectory
public import KdV.Control.MotherControl
public import KdV.Control.EnergyTimeRegularity

@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Filter Set MeasureTheory
open scoped Topology
namespace KdV

theorem preparedGrad_cont {L : ℝ} (ψ : SmoothInput L) (ρ : ℝ) :
    Continuous (Function.uncurry (preparedField ψ ρ).dx) :=
  (prepared_smooth ψ 1).1.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

theorem preparedEnergy_small {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝 0, ‖classicalEnergyPair hL (T := 1) (by norm_num) (preparedField ψ ρ) (preparedGrad_cont ψ ρ)‖ < ε :=
  classicalEnergyPair_small_amplitude hL _ (preparedField ψ) (preparedGrad_cont ψ)
    (prepared_smooth ψ 0).1.continuous (prepared_smooth ψ 1).1.continuous
    (fun t _ x _ => ⟨(prepared_zero_amplitude ψ t x).1,(prepared_zero_amplitude ψ t x).2.1⟩) he

/-- On the preparation interval the actual nonlinear trajectory coincides with
the explicit cutoff Taylor field, at every time including the joining time. -/
theorem prepared_mother_prefix {L T : ℝ} (hc : Critical L) (hL : 0 < L)
    (F : LinearNeumannResponse hL.le (T := 1) (by norm_num)) (ψ : SmoothInput L) (ρ : ℝ) (g : SmoothInput T)
    (Q : ℝ → IntervalL2 L) (cQ : Continuous Q)
    (q : KdVForcing L 1) (hq : ∀ᵐ t ∂intervalMeasure 1, ⇑(q t) =ᵐ[intervalMeasure L] preparedBody ψ ρ t)
    (hqpre : ∀ t ∈ Ioo 0 (1/2 : ℝ), ⇑(Q t) =ᵐ[intervalMeasure L] preparedBody ψ ρ t)
    (hw : ‖classicalEnergyPair hL.le (T := 1) (by norm_num) (preparedField ψ ρ) (preparedGrad_cont ψ ρ)‖ ≤ F.solutionRadius)
    (hs : ‖F.linearInputCLM (shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0)‖ ≤ F.solutionRadius/2) :
    EqOn (energyCurve (F.forcedTrajectory (shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0)))
      (fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont) (Icc 0 (1/2 : ℝ)) := by
  let z := shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0
  let w : LinearInput L 1 := ((0,0),q)
  have sub : Ioo 0 (1/2:ℝ) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
  have hi : ⇑w.1.1 =ᵐ[intervalMeasure L] (preparedField ψ ρ).val 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
    exact hx.trans (prepared_off ψ ρ 0 x (by norm_num)).1.symm
  have hu : ⇑w.1.2 =ᵐ[intervalMeasure 1] fun t => (preparedField ψ ρ).dx t L := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 1)] with t ht
    exact ht.trans (prepared_spatial_boundary ψ ρ t).2.2.symm
  have hctrl : ⇑z.1.2 =ᵐ[intervalMeasure (1/2)] ⇑w.1.2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (shiftedLp_ae (T := 1) (by norm_num) 2 _ (motherControl_smooth g).continuous 0),
      ae_restrict_of_ae_restrict_of_subset sub (Lp.coeFn_zero ℝ 2 (intervalMeasure 1)), ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hv h0 ht
    rw [add_zero] at hv
    exact hv.trans ((motherControl_before g ht.2.le).trans h0.symm)
  have hforce : ⇑z.2 =ᵐ[intervalMeasure (1/2)] ⇑w.2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (shiftedLp_ae (T := 1) (by norm_num) 1 Q cQ 0),
      ae_restrict_of_ae_restrict_of_subset sub hq,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hv hb ht
    exact hv.trans (by rw [add_zero]; exact Lp.ext ((hqpre t ht).trans hb.symm))
  exact (F.prepared_prefix_agreement hc hL (by norm_num) (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    z w (preparedField ψ ρ) (preparedGrad_cont ψ ρ) (fun t _ => ⟨(prepared_spatial_boundary ψ ρ t).1,(prepared_spatial_boundary ψ ρ t).2.1⟩)
    (preparedBody ψ ρ) (fun _ _ _ _ => rfl) hi hu hq rfl hctrl hforce hw hs).1

end KdV
