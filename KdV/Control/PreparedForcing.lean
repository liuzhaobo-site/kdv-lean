module
public import KdV.Control.PastForcing
public import KdV.Control.PreparedTraces

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace KdV

def preparedFullForce {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) : ℝ → IntervalL2 L :=
  bodyState hL (preparedBody ψ) (preparedBody_smooth ψ).continuous r

def preparedPastForce {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) : ℝ → IntervalL2 L :=
  pastPart (1/2) (preparedFullForce hL ψ r)

theorem preparedFullForce_cont {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) :
    Continuous (preparedFullForce hL ψ r) :=
  fieldState_continuous hL (preparedBody ψ r) _

theorem preparedFullForce_ae {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r t : ℝ) :
    ⇑(preparedFullForce hL ψ r t) =ᵐ[intervalMeasure L] preparedBody ψ r t := bodyState_ae _ _ _ _ _

theorem preparedPastForce_C2 {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) :
    ContDiff ℝ 2 (preparedPastForce hL ψ r) :=
  pastBodyState_contDiff_two hL _ (preparedBody_smooth ψ) r (fun x _ => preparedBody_join_jets ψ r x)

theorem preparedPastForce_eq {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) {t : ℝ} (ht : t ≤ 1/2) :
    preparedPastForce hL ψ r t = preparedFullForce hL ψ r t := ite_eq_left ht

theorem preparedPastForce_early {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) {t : ℝ} (ht : t ≤ 1/4) :
    preparedPastForce hL ψ r t = 0 := by
  rw [preparedPastForce_eq hL ψ r (by linarith)]
  apply bodyState_zero
  intro x _
  exact (prepared_off ψ r t x (by rw [abs_of_neg (by linarith)]; linarith)).2

theorem preparedPastForce_late {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) {t : ℝ} (ht : 1/2 ≤ t) :
    preparedPastForce hL ψ r t = 0 := by
  rcases ht.eq_or_lt with he | hs
  · subst t
    rw [preparedPastForce_eq hL ψ r le_rfl]
    exact bodyState_zero hL _ _ (fun x _ => (preparedBody_join_jets ψ r x).1)
  · exact ite_eq_right hs.not_ge

theorem preparedForces_tendsto_zero {L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (ψ : SmoothInput L) :
    Tendsto (fun r => ‖shiftedLp hS 1 (preparedFullForce hL ψ r) (preparedFullForce_cont hL ψ r) 0‖)
      (𝓝 0) (𝓝 0) ∧
    Tendsto (fun r => ‖shiftedLp hS 1 (preparedPastForce hL ψ r) (preparedPastForce_C2 hL ψ r).continuous 0‖)
      (𝓝 0) (𝓝 0) :=
  bodyForcings_tendsto_zero hL hS (preparedBody ψ) (preparedBody_smooth ψ).continuous
    (fun a x _ => (preparedBody_join_jets ψ a x).1) (fun t _ x _ => (prepared_zero_amplitude ψ t x).2.2)

def preparedFullForcing {L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (ψ : SmoothInput L) (r : ℝ) :
    KdVForcing L S := shiftedLp hS 1 (preparedFullForce hL ψ r) (preparedFullForce_cont hL ψ r) 0

theorem preparedFullForcing_ae {L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (ψ : SmoothInput L) (r : ℝ) :
    ∀ᵐ t ∂intervalMeasure S, ⇑(preparedFullForcing hL hS ψ r t) =ᵐ[intervalMeasure L] preparedBody ψ r t := by
  filter_upwards [shiftedLp_ae hS 1 (preparedFullForce hL ψ r) (preparedFullForce_cont hL ψ r) 0] with t ht
  change preparedFullForcing hL hS ψ r t = preparedFullForce hL ψ r (t+0) at ht
  rw [ht,add_zero]
  exact preparedFullForce_ae hL ψ r t

theorem preparedPastForce_ae_of_le {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) {t : ℝ} (ht : t ≤ 1/2) :
    ⇑(preparedPastForce hL ψ r t) =ᵐ[intervalMeasure L] preparedBody ψ r t := by
  rw [preparedPastForce_eq hL ψ r ht]
  exact preparedFullForce_ae hL ψ r t

end KdV
