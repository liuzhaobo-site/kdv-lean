module
public import KdV.Lift.IntervalODE
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section
namespace KdV.Lift

open Set

/-- A nonautonomous affine equation with continuous operator-norm
coefficients is solvable on a compact time interval from either end. -/
theorem affine_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (B : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (p : E) (s : ℝ) (hs : s = a ∨ s = b) :
    ∃ u, u s = p ∧ IsSegmentSolution (fun t q => A t q + B t) a b u := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine bounded_lipschitz_segment (K := C.toNNReal) hab ?_ ?_ p s hs
  · intro t ht
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_add_right]
    exact ((A t).lipschitzWith.dist_le_mul x y).trans <|
      mul_le_mul_of_nonneg_right ((hC t ht).trans (Real.le_coe_toNNReal C)) dist_nonneg
  · intro x
    exact (hA.clm_apply continuousOn_const).add hB

private noncomputable def matrix2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  a • π₁.prod 0 + b • π₂.prod 0 + c • (0 : (ℝ×ℝ) →L[ℝ] ℝ).prod π₁ +
    d • (0 : (ℝ×ℝ) →L[ℝ] ℝ).prod π₂

private theorem matrix2_apply (a b c d : ℝ) (q : ℝ × ℝ) :
    matrix2 a b c d q = (a*q.1+b*q.2, c*q.1+d*q.2) := by
  ext <;> simp [matrix2]

theorem spatial_cauchy_system {L : ℝ} (hL : 0 ≤ L) (y : ℝ → ℝ)
    (hy : ContinuousOn y (Icc 0 L)) (p : ℝ × ℝ) :
    ∃ u : ℝ → ℝ × ℝ, u 0 = p ∧
      IsSegmentSolution (fun x q => (q.2, (1-q.1/6)*y x)) 0 L u := by
  let A := fun x => matrix2 0 1 (-y x/6) 0
  let B : ℝ → ℝ × ℝ := fun x => (0, y x)
  have hA : ContinuousOn A (Icc 0 L) := by unfold A matrix2; fun_prop
  obtain ⟨u,h₀,dh⟩ := affine_segment hL A B hA (continuousOn_const.prodMk hy) p 0 (Or.inl rfl)
  refine ⟨u,h₀,?_⟩
  intro x hx
  convert dh x hx using 1
  change (_, _) = matrix2 _ _ _ _ (u x) + (0, y x)
  rw [matrix2_apply]
  ext <;> dsimp <;> ring

/-- y₁ and y₂ are the traces ∂ₓy(t,0) and ∂ₓ²y(t,0).
The resulting left Cauchy data satisfy both temporal Lax equations. -/
theorem temporal_cauchy_system {T : ℝ} (hT : 0 ≤ T) (y₁ y₂ : ℝ → ℝ)
    (h₁ : ContinuousOn y₁ (Icc 0 T)) (h₂ : ContinuousOn y₂ (Icc 0 T)) :
    ∃ u : ℝ → ℝ × ℝ, u T = 0 ∧ IsSegmentSolution (fun t q =>
      (-q.2 - (1-q.1/6)*y₁ t, -(y₁ t*q.2/6) - (1-q.1/6)*y₂ t)) 0 T u := by
  let A := fun t => matrix2 (y₁ t/6) (-1) (y₂ t/6) (-y₁ t/6)
  let B := fun t => (-y₁ t, -y₂ t)
  have hA : ContinuousOn A (Icc 0 T) := by unfold A matrix2; fun_prop
  obtain ⟨u,hT₀,dh⟩ := affine_segment hT A B hA (h₁.neg.prodMk h₂.neg) 0 T (Or.inr rfl)
  refine ⟨u,hT₀,?_⟩
  intro t ht
  convert dh t ht using 1
  change (_, _) = matrix2 _ _ _ _ (u t) + (-y₁ t,-y₂ t)
  rw [matrix2_apply]
  ext <;> dsimp <;> ring

end KdV.Lift
