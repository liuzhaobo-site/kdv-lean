module

public import KdV.Control.DelayWeak
public import KdV.Control.ForcedParameter

@[expose] public section
noncomputable section
namespace KdV
open Set Filter MeasureTheory
open scoped Topology

theorem rightShiftEnergy_state {L S h : ℝ} {hL : 0 ≤ L} {hS : 0 ≤ S} (hh : 0 ≤ h)
    (Y : EnergyBanach hL hS) (hin : flattenProfile hS Y.val.1 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 S) :
    flattenProfile hS (rightShiftEnergy hh Y hin).val.1 t = rightShift h (flattenProfile hS Y.val.1) t :=
  flatten_delayedProfile hh Y hin ht

/-- Delaying one representative f(t+s+h) gives f(t+s), including the past
where the interval delay inserts zero. -/
theorem rightShiftLp_of_translated {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    {S s h ε : ℝ} (hh : 0 ≤ h) {f : ℝ → E} (hzero : ∀ t ≤ ε, f t = 0) (hs : s+h ≤ ε)
    {u w : Lp E p (intervalMeasure S)} (hu : ⇑u =ᵐ[intervalMeasure S] fun t => f (t+(s+h)))
    (hw : ⇑w =ᵐ[intervalMeasure S] fun t => f (t+s)) : rightShiftLp hh u = w := by
  apply Lp.ext
  filter_upwards [rightShiftLp_ae hh u,rightShift_ae_transfer hh hu,hw] with t h₁ h₂ h₃
  rw [h₁,h₃]
  by_cases ht : h<t
  · simpa [rightShift,ht,show t-h+(s+h)=t+s by ring] using h₂ ht
  · rw [hzero _ (by linarith [le_of_not_gt ht])]
    simp [rightShift,ht]

set_option maxHeartbeats 1400000 in
theorem LinearNeumannResponse.forcedTrajectory_delay {L S h : ℝ} (hc : Critical L)
    (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h)
    {d e : LinearInput L S} (hd : ‖F.linearInputCLM d‖ ≤ F.solutionRadius/2)
    (he : ‖F.linearInputCLM e‖ ≤ F.solutionRadius/2) (hd0 : d.1.1=0) (he0 : e.1.1=0)
    (hu : rightShiftLp hh d.1.2=e.1.2) (hq : rightShiftLp hh d.2=e.2) :
    let Y := F.forcedTrajectory d
    let hin := (F.forcedTrajectory_weak hd).1.trans hd0
    rightShiftEnergy hh Y hin = F.forcedTrajectory e := by
  let Y := F.forcedTrajectory d
  obtain ⟨h0,hw⟩ := F.forcedTrajectory_weak hd
  have hin : flattenProfile hS.le Y.val.1 0 = 0 := h0.trans hd0
  have d1 : d.1 = (0,d.1.2) := Prod.ext hd0 rfl
  rw [d1] at hw
  have H := nonlinear_forcedWeak_rightShift hc hL hS F hh Y hin hw
  apply F.forcedTrajectory_unique he ((rightShiftEnergy_norm_le hh Y hin).trans (F.forcedTrajectory_spec hd).1)
  refine ⟨H.1.trans he0.symm,?_⟩
  have e1 : e.1 = (0,rightShiftLp hh d.1.2) := Prod.ext he0 hu.symm
  rw [e1,← hq]; exact H.2

/-- A signed translation of the smooth data is a signed local translation of
the actual small solution. A single parameter neighborhood works on the entire
closed interior time segment [a,b]. -/
theorem LinearNeumannResponse.forcedTrajectory_local_translation {L S a b ε : ℝ}
    (hc : Critical L) (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le)
    (ha : 0<a) (hb : b<S) (hε : 0<ε) (z : ℝ → LinearInput L S)
    (g : ℝ → ℝ) (Q : ℝ → IntervalL2 L) (g0 : ∀ t ≤ ε, g t=0) (Q0 : ∀ t ≤ ε, Q t=0)
    (hd : ∀ᶠ s in 𝓝 0, ‖F.linearInputCLM (z s)‖ ≤ F.solutionRadius/2)
    (hz : ∀ᶠ s in 𝓝 0, (z s).1.1=0)
    (hg : ∀ᶠ s in 𝓝 0, ⇑(z s).1.2 =ᵐ[intervalMeasure S] fun t => g (t+s))
    (hq : ∀ᶠ s in 𝓝 0, ⇑(z s).2 =ᵐ[intervalMeasure S] fun t => Q (t+s)) :
    ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc a b,
      flattenProfile hS.le (F.forcedTrajectory (z s)).val.1 τ =
        flattenProfile hS.le (F.forcedTrajectory (z 0)).val.1 (τ+s) := by
  have H0 := hd.self_of_nhds
  have Z0 := hz.self_of_nhds
  have G0 := hg.self_of_nhds
  have P0 := hq.self_of_nhds
  filter_upwards [hd,hz,hg,hq,Ioi_mem_nhds (show -a < (0:ℝ) by linarith),
    Iio_mem_nhds (show (0:ℝ) < S-b by linarith),Iio_mem_nhds hε] with s H Z G P hlo hhi he τ hτ
  change -a<s at hlo
  change s<S-b at hhi
  change s<ε at he
  have hτ0 : 0<τ := ha.trans_le hτ.1
  have hτS : τ∈Icc 0 S := ⟨hτ0.le,hτ.2.trans hb.le⟩
  have Hτs : τ+s ∈ Icc 0 S := ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
  rcases le_total 0 s with hs|hs
  · have ueq : rightShiftLp hs (z s).1.2=(z 0).1.2 :=
      rightShiftLp_of_translated hs g0 (by simpa using he.le : 0+s ≤ ε) (by simpa using G) G0
    have qeq : rightShiftLp hs (z s).2=(z 0).2 :=
      rightShiftLp_of_translated hs Q0 (by simpa using he.le : 0+s ≤ ε) (by simpa using P) P0
    have eq := F.forcedTrajectory_delay hc hL hS hs H H0 Z Z0 ueq qeq
    have point := congrArg (fun Y : EnergyBanach hL.le hS.le => flattenProfile hS.le Y.val.1 (τ+s)) eq
    rw [← point,rightShiftEnergy_state hs _ _ Hτs]
    simp [rightShift,show s<τ+s by linarith]
  · have hh := neg_nonneg.mpr hs
    have ueq : rightShiftLp hh (z 0).1.2=(z s).1.2 :=
      rightShiftLp_of_translated hh g0 (by linarith : s+-s ≤ ε) (by simpa using G0) G
    have qeq : rightShiftLp hh (z 0).2=(z s).2 :=
      rightShiftLp_of_translated hh Q0 (by linarith : s+-s ≤ ε) (by simpa using P0) P
    have eq := F.forcedTrajectory_delay hc hL hS hh H0 H Z0 Z ueq qeq
    have point := congrArg (fun Y : EnergyBanach hL.le hS.le => flattenProfile hS.le Y.val.1 τ) eq
    rw [← point,rightShiftEnergy_state hh _ _ hτS]
    simp [rightShift,show -s<τ by linarith [hτ.1]]

end KdV
