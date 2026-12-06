module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

public section

namespace KdV.Estimates

theorem absorb_terminal {K Y Z : ℝ} (hZ : 0 ≤ Z)
    (hsmall : K*Y ≤ 1/2) (h : Z ≤ K*Y*(1+Z)) : Z ≤ 2*K*Y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hZ]

theorem terminal_moment {K M Y Z J : ℝ} (hM : 0 ≤ M)
    (hZ : 0 ≤ Z) (hsmall : K*Y ≤ 1/2)
    (h : Z ≤ K*Y*(1+Z)) (hJ : J ≤ M*(Z+Z^2)) : J ≤ (4*M*K)*Y := by
  have hb := absorb_terminal hZ hsmall h
  have hz1 : Z ≤ 1 := by linarith
  calc
    J ≤ M*(Z+Z^2) := hJ
    _ ≤ M*(2*Z) := by gcongr; nlinarith [mul_nonneg hZ (sub_nonneg.mpr hz1)]
    _ ≤ M*(2*(2*K*Y)) := by gcongr
    _ = (4*M*K)*Y := by ring

theorem terminal_lower_bound {C ρ Y J₀ J₁ : ℝ} (hC : 0 < C)
    (hi : 5*ρ ≤ J₀) (hm : J₀ ≤ J₁) (ht : J₁ ≤ C*Y) : (5/C)*ρ ≤ Y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith

end KdV.Estimates
