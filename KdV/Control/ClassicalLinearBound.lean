module
public import KdV.Control.DenseLinearResponse
public import KdV.Control.LinearEnergyEstimate
public import KdV.Estimates.SmoothMoment
public import KdV.Control.ClassicalGreen
@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace KdV
open Estimates

/-- The multiplier estimate yields a uniform bound in the actual closed-kernel
energy norm for data measured by the Banach product norm. -/
theorem classicalLinearSolver_bound {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (d : LinearInput L T) (a : EnergyBanach hL hT) (Y : Moment.ClassicalField L)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0)
    (hi : ⇑d.1.1 =ᵐ[intervalMeasure L] Y.val 0)
    (hb : ⇑d.1.2 =ᵐ[intervalMeasure T] fun t => Y.dx t L)
    (hq : ∀ᵐ t ∂intervalMeasure T, ⇑(d.2 t) =ᵐ[intervalMeasure L] f t)
    (hv : ∀ t : Icc (0:ℝ) T, ⇑(a.val.1 t) =ᵐ[intervalMeasure L] Y.val t)
    (hg : ∀ᵐ t ∂intervalMeasure T, ⇑(a.val.2 t) =ᵐ[intervalMeasure L] Y.dx t) :
    ‖a‖ ≤ (3*(2+Real.sqrt ((16+6*L)/3)))*‖d‖ := by
  let H := fun t => spatialH1 L (Y.val t) (Y.dx t)
  let g := fun t => spatialL2 L (Y.dx t)
  let C := 2+Real.sqrt ((16+6*L)/3)
  have cC : 0 ≤ C := by dsimp [C]; positivity
  have contg : Continuous g := by
    have hfun : g = fun t => ‖fieldState hL _ hx t‖ := funext (fun t =>
      spatialL2_eq_norm hL _ (fieldState_ae hL _ hx t).symm)
    rw [hfun]; exact (fieldState_continuous hL _ hx).norm
  have contv : Continuous (fun t => spatialL2 L (Y.val t)) := by
    have hfun : (fun t => spatialL2 L (Y.val t)) = fun t => ‖fieldState hL _ Y.cont t‖ :=
      funext (fun t => spatialL2_eq_norm hL _ (fieldState_ae hL _ Y.cont t).symm)
    rw [hfun]; exact (fieldState_continuous hL _ Y.cont).norm
  have contH : Continuous H := Real.continuous_sqrt.comp ((contv.pow 2).add (contg.pow 2))
  have gradBound : ‖a.val.2‖ ≤ spatialL2 T H := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    change ‖a.val.2‖^2 ≤ (spatialL2 T H)^2
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,spatialL2_sq hT,← integral_intervalMeasure hT]
    have h₁ := L2.integrable_inner (𝕜 := ℝ) a.val.2 a.val.2
    have h₂ := (segment_memLp (T := T) 1 (contH.pow 2)).integrable (by norm_num : (1:ENNReal) ≤ 1)
    apply MeasureTheory.integral_mono_ae h₁ h₂
    filter_upwards [hg] with t hx'
    rw [real_inner_self_eq_norm_sq,← spatialL2_eq_norm hL _ hx'.symm]
    change g t ^ 2 ≤ (Real.sqrt ((spatialL2 L (Y.val t))^2 + (g t)^2))^2
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [sq_nonneg (spatialL2 L (Y.val t))]
  have hfn : (∫ t in 0..T, spatialL2 L (f t)) = ‖d.2‖ := by
    rw [← integral_intervalMeasure hT,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hq] with t hq'
    exact spatialL2_eq_norm hL _ hq'.symm
  have bound (t : Icc (0:ℝ) T) : ‖a.val.1 t‖ + spatialL2 T H ≤ (3*C)*‖d‖ := by
    have h := linear_energy_estimate hL hT hT₁ Y f hf hx eqn bc t t.property
    rw [spatialL2_eq_norm hL _ hi.symm,spatialL2_eq_norm hT _ hb.symm,hfn,
      spatialL2_eq_norm hL _ (hv t).symm] at h
    have h₁ : ‖d.1.1‖ ≤ ‖d‖ := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : ‖d.1.2‖ ≤ ‖d‖ := (le_max_right _ _).trans (le_max_left _ _)
    have h₃ : ‖d.2‖ ≤ ‖d‖ := le_max_right _ _
    exact h.trans (by calc
      C*(‖d.1.1‖+‖d.1.2‖+‖d.2‖) ≤ C*(3*‖d‖) := mul_le_mul_of_nonneg_left (by linarith) cC
      _ = _ := by ring)
  change max ‖a.val.1‖ ‖a.val.2‖ ≤ _
  refine max_le ((ContinuousMap.norm_le _ (by positivity : 0 ≤ 3*C*‖d‖)).mpr ?_) ?_
  · intro t; linarith [bound t,show 0 ≤ spatialL2 T H from Real.sqrt_nonneg _]
  · exact gradBound.trans (by linarith [bound ⟨0,le_rfl,hT⟩,norm_nonneg (a.val.1 ⟨0,le_rfl,hT⟩)])

end KdV
