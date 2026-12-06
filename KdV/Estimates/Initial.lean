module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

public section

namespace KdV.Estimates

/-- A square completion with an explicit loss constant. -/
theorem young_square {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    x*y ≤ a/2*x^2 + y^2/(2*a) := by
  have h := sq_nonneg (a*x-y)
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2*a by positivity)).mp
  field_simp
  nlinarith

/-- Coercivity on the affine subspace combined with an error estimate off it.
H, E and Z are the three norms of h, z-h and z, respectively. -/
theorem affine_perturbation {c K H E Z Q : ℝ} (hc : 0 < c)
    (hZ : 0 ≤ Z) (htri : Z ≤ H+E)
    (hQ : c*H^2-2*K*H*E-K*E^2 ≤ Q) :
    c/4*Z^2 - (c/2+K+2*K^2/c)*E^2 ≤ Q := by
  have hy := young_square hc H (2*K*E)
  have hs : Z^2 ≤ 2*H^2+2*E^2 := by
    nlinarith [sq_nonneg (H-E), mul_nonneg (sub_nonneg.mpr htri)
      (show 0 ≤ H+E+Z by linarith)]
  have hcs := mul_le_mul_of_nonneg_left hs (show 0 ≤ c/4 by positivity)
  have hid : (2*K*E)^2/(2*c) = (2*K^2/c)*E^2 := by field_simp
  rw [hid] at hy
  linarith only [hcs, hy, hQ]

/-- Substitute the spatial equation into the Taylor loss, with all constants explicit. -/
theorem curvature_loss {d B ρ Z D : ℝ} (hd : 0 ≤ d)
    (h : d ≤ B*ρ*(1+Z)) (hD : 0 ≤ D) :
    D*d^2 ≤ (D*B^2)*ρ^2*(1+Z)^2 := by
  have hsq : d^2 ≤ (B*ρ*(1+Z))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B*ρ*(1+Z)+d by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hD]

/-- The completed-square estimate for J(0), valid without any smallness of Z. -/
theorem initial_moment {c E M ρ Z Q J : ℝ} (hc : 0 < c) (hE : 0 ≤ E)
    (hsmall : 2*E*ρ^2 ≤ c/2) (hQ : c*Z^2-E*ρ^2*(1+Z)^2 ≤ Q)
    (hJ : 6*ρ-M*ρ*Z+Q ≤ J) :
    6*ρ-(2*E+M^2/(2*c))*ρ^2 ≤ J := by
  have hy := young_square hc Z (M*ρ)
  have hid : (M*ρ)^2/(2*c) = (M^2/(2*c))*ρ^2 := by ring
  rw [hid] at hy
  have h1 : (1+Z)^2 ≤ 2+2*Z^2 := by nlinarith [sq_nonneg (Z-1)]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hE (sq_nonneg ρ))
  have h3 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg Z)
  linarith only [h2, h3, hQ, hJ, hy]

theorem initial_five {ρ C J : ℝ} (hρ : 0 ≤ ρ) (hsmall : C*ρ ≤ 1)
    (hJ : 6*ρ-C*ρ^2 ≤ J) : 5*ρ ≤ J := by
  nlinarith [mul_le_mul_of_nonneg_right hsmall hρ]

end KdV.Estimates
