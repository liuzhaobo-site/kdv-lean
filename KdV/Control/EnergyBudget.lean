module

public import KdV.Control.ClassicalEnergy
public import KdV.Estimates.Sobolev
public section

open Set MeasureTheory
namespace KdV

/-- Budget for a smooth controlled trajectory: no high-order norm of its
Neumann input is needed to control the full time supremum of its L² norm. -/
theorem energy_budget {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (y yt v w k : ℝ → ℝ → ℝ) (hy : Continuous (Function.uncurry y))
    (hyt : Continuous (Function.uncurry yt)) (hv : Continuous (Function.uncurry v))
    (ht : ∀ s x, x ∈ uIcc 0 L → HasDerivAt (fun τ => y τ x) (yt s x) s)
    (hx : ∀ s ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, HasDerivAt (y s) (v s x) x ∧
      HasDerivAt (v s) (w s x) x ∧ HasDerivAt (w s) (k s x) x)
    (hpde : ∀ s ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, yt s x + v s x + k s x + y s x*v s x = 0)
    (hbd : ∀ s ∈ Icc 0 T, y s 0 = 0 ∧ y s L = 0)
    {t : ℝ} (hm : t ∈ Icc 0 T) :
    Estimates.spatialL2 L (y t) ≤ Estimates.spatialL2 L (y 0) +
      Estimates.spatialL2 T (fun τ => v τ L) := by
  let E := fun s => ∫ x in (0:ℝ)..L, (y s x)^2
  let R := fun s => (v s L)^2
  let P := fun s => (v s 0)^2
  have hR : Continuous R := (hv.comp (continuous_id.prodMk continuous_const)).pow 2
  have hP : Continuous P := (hv.comp (continuous_id.prodMk continuous_const)).pow 2
  have hD : ∀ s ∈ Icc 0 T, HasDerivAt E (R s - P s) s := by
    intro s hs
    exact classical_energy_rate y yt v w k (fun u => hy.comp (continuous_const.prodMk continuous_id))
      ((continuous_const.mul hy).mul hyt) (fun x hx τ => ht τ x hx) (hx s hs) (hpde s hs)
      (hbd s hs).1 (hbd s hs).2
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s hs => hD s ((Icc_subset_Icc_right hm.2) ((uIcc_of_le hm.1) ▸ hs)))
    ((hR.sub hP).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (hR.intervalIntegrable _ _) (hP.intervalIntegrable _ _)] at hft
  have hP0 : 0 ≤ ∫ s in (0:ℝ)..t, P s :=
    intervalIntegral.integral_nonneg hm.1 (fun _ _ => sq_nonneg _)
  have hR0 : 0 ≤ ∫ s in t..T, R s :=
    intervalIntegral.integral_nonneg hm.2 (fun _ _ => sq_nonneg _)
  have hspl := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hR.intervalIntegrable 0 t)
    (hR.intervalIntegrable t T)
  have hineq : E t ≤ E 0 + ∫ s in (0:ℝ)..T, R s := by linarith
  have h₁ := Estimates.spatialL2_sq hL (y t)
  have h₂ := Estimates.spatialL2_sq hL (y 0)
  have h₃ := Estimates.spatialL2_sq hT (fun τ => v τ L)
  have n₂ : 0 ≤ Estimates.spatialL2 L (y 0) := Real.sqrt_nonneg _
  have n₃ : 0 ≤ Estimates.spatialL2 T (fun τ => v τ L) := Real.sqrt_nonneg _
  dsimp [E,R] at hineq
  nlinarith [mul_nonneg n₂ n₃]

end KdV
