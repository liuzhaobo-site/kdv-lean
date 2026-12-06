module
public import KdV.Lift.CauchySystems
public import KdV.Lift.Profiles
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace KdV.Lift

open Set

/-- A C¹ extension to all real times of the two terminally prescribed left
Cauchy data. The boundary evolution laws are asserted only on the actual
time interval, with ordinary derivatives also at its endpoints. -/
theorem c1_terminal_data {T : ℝ} (hT : 0 ≤ T) (y₁ y₂ : ℝ → ℝ)
    (h₁ : ContinuousOn y₁ (Icc 0 T)) (h₂ : ContinuousOn y₂ (Icc 0 T)) :
    ∃ p : ℝ → ℝ × ℝ, ContDiff ℝ 1 p ∧ p T = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt p
        (-(p t).2-(1-(p t).1/6)*y₁ t, -(y₁ t*(p t).2/6)-(1-(p t).1/6)*y₂ t) t := by
  obtain ⟨u,hu,du⟩ := temporal_cauchy_system hT y₁ y₂ h₁ h₂
  let V := fun t (q : ℝ×ℝ) =>
    (-q.2-(1-q.1/6)*y₁ t, -(y₁ t*q.2/6)-(1-q.1/6)*y₂ t)
  have hc : ContinuousOn u (Icc 0 T) := fun s hs => (du s hs).continuousWithinAt
  have hv : ContinuousOn (fun s => V s (u s)) (Icc 0 T) := by dsimp [V]; fun_prop
  let F : Profile T (ℝ×ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hv⟩
  let v := extendProfile hT F
  have hvc := extendProfile_continuous hT F
  have v_eq {t} (h : t ∈ Icc 0 T) : v t = V t (u t) := by
    dsimp [v,extendProfile]; rw [projIcc_of_mem hT h]; rfl
  let p := fun t : ℝ => ∫ s in T..t, v s
  have dp (t) : HasDerivAt p (v t) t := intervalIntegral.integral_hasDerivAt_right
    (hvc.intervalIntegrable T t) hvc.stronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt
  have hpu {t} (ht : t ∈ Icc 0 T) : p t = u t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := u) ht.2
      (hc.mono (Icc_subset_Icc_left ht.1)) (f' := v) (fun s hs => by
        have hi : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs.1,hs.2⟩
        rw [v_eq (Ioo_subset_Icc_self hi)]
        exact (du s (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2))
      (hvc.intervalIntegrable t T)
    dsimp [p]
    rw [intervalIntegral.integral_symm, h, hu, zero_sub, neg_neg]
  refine ⟨p,contDiff_one_iff_deriv.mpr ⟨fun t => (dp t).differentiableAt,?_⟩,by simp [p],?_⟩
  · have h : deriv p = v := funext fun t => (dp t).deriv
    rw [h]; exact hvc
  · intro t ht
    rw [hpu ht]
    change HasDerivAt p (V t (u t)) t
    rw [← v_eq ht]
    exact dp t

end KdV.Lift
