module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KdV.Lift

open Set

/-- A continuous-coefficient scalar second order ODE has no nonzero solution
with zero Cauchy data. For the defect equation take c = -y/6. -/
theorem zero_cauchy_unique {a b : ℝ} {c r v : ℝ → ℝ}
    (hc : ContinuousOn c (Icc a b))
    (hr : ∀ x ∈ Icc a b, HasDerivAt r (v x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (c x * r x) x)
    (ha : r a = 0) (ha' : v a = 0) : ∀ x ∈ Icc a b, r x = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K : NNReal := ⟨max 1 C, (zero_le_one.trans (le_max_left _ _))⟩
  let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun x p => (p.2, c x * p.1)
  have hLip (x : ℝ) (hx : x ∈ Ico a b) : LipschitzWith K (V x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro p q
    change max (dist p.2 q.2) (dist (c x * p.1) (c x * q.1)) ≤
      max 1 C * max (dist p.1 q.1) (dist p.2 q.2)
    apply max_le
    · simpa using mul_le_mul (le_max_left 1 C)
        (le_max_right (dist p.1 q.1) (dist p.2 q.2)) dist_nonneg
        (zero_le_one.trans (le_max_left _ _))
    · have hcx : |c x| ≤ max 1 C :=
        (hC x ⟨hx.1, hx.2.le⟩).trans (le_max_right 1 C)
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      exact mul_le_mul hcx (le_max_left (dist p.1 q.1) (dist p.2 q.2)) (abs_nonneg _)
        (zero_le_one.trans (le_max_left _ _))
  let f : ℝ → ℝ × ℝ := fun x => (r x, v x)
  have hdiff (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (V x (f x)) x :=
    (hr x hx).prodMk (hv x hx)
  have heq : EqOn f (fun _ => (0 : ℝ × ℝ)) (Icc a b) := by
    refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun x hx => (hLip x hx).lipschitzOnWith)
      (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const ?_ (fun _ _ => mem_univ _) ?_
    · intro x _
      have hV : V x (0 : ℝ × ℝ) = 0 := by
        change (0, c x * 0) = (0, 0)
        rw [mul_zero]
      rw [hV]
      exact (hasDerivAt_const x (0 : ℝ × ℝ)).hasDerivWithinAt
    · change (r a, v a) = (0, 0)
      rw [ha, ha']
  intro x hx
  exact congrArg Prod.fst (heq hx)

end KdV.Lift
