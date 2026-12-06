module
public import KdV.Paper.JetClassicalExistence
public import KdV.Control.NonlinearRestriction
public import KdV.Control.PreparedJoin
public import KdV.Control.MotherTrajectory

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter
open scoped Topology

/-- From the prepared unit-time solution to the physical classical
nonlinear KdV solution for the given smooth input and amplitude. -/
theorem prepared_mother_classical {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (hshort : T ≤ 1/4) (F : LinearNeumannResponse hL.le (by norm_num : 0 ≤ (1:ℝ)))
    (Fₜ : LinearNeumannResponse hL.le hT.le) (ψ : SmoothInput L) (g : SmoothInput T) (ρ : ℝ)
    (Q : ℝ → IntervalL2 L) (cQ : ContDiff ℝ 2 Q)
    (early : ∀ t ≤ 1/4, Q t = 0) (off : ∀ t ∈ Icc 0 T, Q (1/2+t) = 0)
    (small : ‖F.linearInputCLM (motherInput g Q cQ.continuous 0)‖ < F.solutionRadius/2)
    (agree : EqOn (energyCurve (F.forcedTrajectory (motherInput g Q cQ.continuous 0)))
      (fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont) (Icc 0 (1/2))) :
    ∃ Z : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Z.y t L = 0 ∧ Z.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Z.y 0 x = (ρ • ψ) x := by
  let z := motherInput g Q cQ.continuous
  let Y := fun s => F.forcedTrajectory (z s)
  let P := fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  have hab : 1/2+T ≤ 1 := by linarith
  obtain ⟨hy,hs⟩ := F.motherTrajectory_family hc hL hshort g Q cQ early small
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun s => energyCurve (Y s) (1/2+t)) =ᶠ[𝓝 0] fun s => energyCurve (Y 0) (1/2+t+s) :=
    hs.mono fun _ H => H _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hval,hvel⟩ := preparedState_at_join hL.le ψ ρ
  have hist : energyCurve (Y 0) =ᶠ[𝓝[Iic (1/2:ℝ)] (1/2)] P :=
    left_history_of_prefix (by norm_num) agree
  apply classical_of_translated_family hc hL hT (by norm_num) ha hab (ρ • ψ)
    (initialJet (ρ • ψ) 1) g Y hy he P hval hvel.hasDerivWithinAt hist
  obtain ⟨_,hw⟩ := F.forcedTrajectory_weak (z := z 0) small.le
  have U : ⇑(z 0).1.2 =ᵐ[intervalMeasure 1] motherControl g := by
    simpa only [z,motherInput,shiftedInput,add_zero] using shiftedLp_ae (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous 0
  have B : ⇑(z 0).2 =ᵐ[intervalMeasure 1] Q := by
    simpa only [z,motherInput,shiftedInput,add_zero] using shiftedLp_ae (T := 1) (by norm_num) 1 Q cQ.continuous 0
  have eu : ⇑(testState g) =ᵐ[intervalMeasure T] fun t => (z 0).1.2 (1/2+t) := by
    filter_upwards [(smooth_memLp g).coeFn_toLp,interval_translate_ae ha hab U] with t et eu
    rw [et,eu,motherControl,add_sub_cancel_left]
  have eq : ∀ᵐ t ∂intervalMeasure T, (z 0).2 (1/2+t) = 0 := by
    filter_upwards [interval_translate_ae ha hab B,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t he hi
    exact he.trans (off t (Ioo_subset_Icc_self hi))
  have H := nonlinearWeak_restrict_translate hc hL (by norm_num : 0 < (1:ℝ)) hT ha hab Fₜ
    (Y 0) hw (testState g) eu eq
  have ei : energyCurve (Y 0) (1/2) = testState (ρ • ψ) :=
    (agree (right_mem_Icc.mpr ha)).trans hval
  simpa only [ei] using H

end KdV
