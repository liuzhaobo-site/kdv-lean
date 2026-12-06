module

public import KdV.Control.KernelResidual
public import KdV.Control.DelayEnergy

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

private theorem delayed_integral {L S h : ℝ} (hL : 0 < L) (hS : 0 < S) (hh : 0 ≤ h)
    (χ : SmoothInput L) (W : AdjointKernel χ) (a : SmoothInput S) {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 S)) {u : IntervalL2 S} {q : KdVForcing L S} (hw : ForcedWeak L S (0,u) q y) :
    (∫ t,W.load (a t) (deriv a t) (rightShiftLp hh u t,rightShift h y t,rightShiftLp hh q t) ∂intervalMeasure S) = 0 := by
  let D := fun t => (u t,y t,q t)
  let K := fun t => W.load (a t) (deriv a t)
  let b := fun t => a (t+h)
  have hb : ContDiff ℝ ∞ b := a.contDiff.comp (contDiff_id.add contDiff_const)
  have db (t : ℝ) : deriv b t = deriv a (t+h) := by
    simpa [b,Function.comp_def] using ((a.contDiff.differentiable (by simp) (t+h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)).deriv
  have end0 {t : ℝ} (ht : S ≤ t+h) : a (t+h) = 0 ∧ deriv a (t+h) = 0 := by
    have h' : t+h ∉ tsupport a := fun hmem => (not_lt_of_ge ht) (a.tsupport_subset hmem).2
    exact ⟨image_eq_zero_of_notMem_tsupport h',deriv_of_notMem_tsupport h'⟩
  have E := W.forced_integral hL hS hb (end0 (le_add_of_nonneg_right hh)).1 hy (Or.inl rfl) hw
  calc
    _ = ∫ t,K t (rightShift h D t) ∂intervalMeasure S := by
      apply integral_congr_ae
      filter_upwards [rightShiftLp_ae hh u,rightShiftLp_ae hh q] with t hu hq
      rw [hu,hq]
      by_cases ht : h<t <;> simp [K,D,rightShift,ht,AdjointKernel.load]
    _ = ∫ t,K (t+h) (D t) ∂intervalMeasure (S-h) := rightShift_integral hh D K (by simp [K,AdjointKernel.load])
    _ = ∫ t,K (t+h) (D t) ∂intervalMeasure S := integral_prefix_of_tail_zero (sub_le_self S hh) _ (by
      intro t _ ht; obtain ⟨ha,hd⟩ := end0 (by linarith : S ≤ t+h); simp [K,AdjointKernel.load,ha,hd])
    _ = 0 := by simpa only [db,b,K,D] using E

theorem ForcedWeak.congr_state {L T : ℝ} {d : NeumannData L T} {q : KdVForcing L T}
    {y z : ℝ → IntervalL2 L} (H : ForcedWeak L T d q y) (he : y =ᵐ[intervalMeasure T] z) :
    ForcedWeak L T d q z := by
  intro φ hφ
  refine Eq.trans ?_ (H φ hφ)
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

/-- Delay covariance of the real weak KdV equation on a fixed time interval.
The kernel tests establish equality with the actual linear response, hence
the delayed field satisfies every C³ terminal-vanishing spacetime test. -/
theorem forcedWeak_rightShift {L S h : ℝ} (hc : Critical L) (hL : 0 < L) (hS : 0 < S)
    (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h) {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 S)) (h0 : y 0 = 0) {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (0,u) q y) :
    ForcedWeak L S (0,rightShiftLp hh u) (rightShiftLp hh q) (rightShift h y) := by
  let U := rightShiftLp hh u
  let Q := rightShiftLp hh q
  let Y := F.data (0,U)+F.source Q
  let z := flattenProfile hS.le Y.val.1
  let v := rightShift h y
  have H := (F.represents (0,U) Q Y).mp rfl
  have cz : ContinuousOn z (Icc 0 S) := (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  have cv := rightShift_continuousOn hS.le hh hy h0
  have Z : ZeroKernelTests L S (fun t => z t - v t) := by
    intro χ W a
    have j1 := W.forced_integral hL hS a.contDiff (test_iterate_boundary a 0).2.1 cz (Or.inl rfl) H.2
    have j2 := delayed_integral hL hS hh χ W a hy hw
    have i1 := W.load_integrable a.contDiff cz U Q
    have i2 := W.load_integrable a.contDiff cv U Q
    calc
      _ = ∫ t,W.load (a t) (deriv a t) (U t,z t,Q t)-
          W.load (a t) (deriv a t) (U t,v t,Q t) ∂intervalMeasure S := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        dsimp only
        rw [W.probe]; simp only [AdjointKernel.load,inner_sub_right]; ring
      _ = 0 := by rw [integral_sub i1 i2,j1,j2,sub_self]
  have Z0 : (fun t => z t-v t) 0 = 0 := by
    have hZ : z 0 = 0 := H.1
    simp [v,rightShift,not_lt_of_ge hh,hZ]
  have eq := Z.zero_trajectory hc hS (cz.sub cv) Z0
  apply H.2.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact sub_eq_zero.mp (eq (Ioo_subset_Icc_self ht))

/-- Right shift with a zero past commutes with the equation forced by the
actual quadratic term and with its boundary control and arbitrary body source. -/
theorem nonlinear_forcedWeak_rightShift {L S h : ℝ} (hc : Critical L) (hL : 0 < L) (hS : 0 < S)
    (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h) (Y : EnergyBanach hL.le hS.le)
    (hin : flattenProfile hS.le Y.val.1 0 = 0) {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (0,u) (q-energyProductCLM hL.le hS.le Y Y) (flattenProfile hS.le Y.val.1)) :
    let Z := rightShiftEnergy hh Y hin
    flattenProfile hS.le Z.val.1 0 = 0 ∧
      ForcedWeak L S (0,rightShiftLp hh u) (rightShiftLp hh q-energyProductCLM hL.le hS.le Z Z)
        (flattenProfile hS.le Z.val.1) := by
  let Z := rightShiftEnergy hh Y hin
  have he {t : ℝ} (ht : t ∈ Icc 0 S) :
      flattenProfile hS.le Z.val.1 t = rightShift h (flattenProfile hS.le Y.val.1) t :=
    flatten_delayedProfile hh Y hin ht
  refine ⟨?_,?_⟩
  · rw [he (left_mem_Icc.mpr hS.le)]; simp [rightShift,not_lt_of_ge hh]
  · have H := forcedWeak_rightShift hc hL hS F hh
      (Y.val.1.continuous.comp continuous_projIcc).continuousOn hin hw
    rw [rightShiftLp_sub,← rightShift_energyProduct hh Y hin] at H
    apply H.congr_state
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (he (Ioo_subset_Icc_self ht)).symm

end KdV
