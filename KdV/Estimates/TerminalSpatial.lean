module

public import KdV.Estimates.Sobolev
public import KdV.Estimates.Taylor
public import KdV.Estimates.Terminal

@[expose] public section

open Set MeasureTheory intervalIntegral
namespace KdV.Estimates

noncomputable def moment (L : ℝ) (z θ₂ w : ℝ → ℝ) :=
  ∫ x in 0..L, (6*z x+(z x)^2/2)*θ₂ x-w x*(z x)^2

/-- An estimate on the actual terminal moment with constants depending only on L and
the fixed coefficients. All endpoint and spatial differential conditions are explicit. -/
theorem terminal_spatial {L M : ℝ} (hL : 0 < L) {z g g₂ y θ₂ w : ℝ → ℝ}
    (hz : ∀ x ∈ Icc 0 L, HasDerivAt z (g x) x)
    (hg : ∀ x ∈ Icc 0 L, HasDerivAt g (g₂ x) x)
    (hc : ContinuousOn g₂ (Icc 0 L)) (hy : ContinuousOn y (Icc 0 L))
    (hθ : ContinuousOn θ₂ (Icc 0 L)) (hw : ContinuousOn w (Icc 0 L))
    (heq : ∀ x ∈ Icc 0 L, g₂ x = (1-z x/6)*y x)
    (h₀ : z 0 = 0) (h₁ : g 0 = 0)
    (hMθ : ∀ x ∈ Icc 0 L, |θ₂ x| ≤ M) (hMw : ∀ x ∈ Icc 0 L, |w x| ≤ M)
    (hsmall : (L*Real.sqrt L)*spatialL2 L y ≤ 1/2) :
    moment L z θ₂ w ≤ (4*(6*M*L)*(L*Real.sqrt L))*spatialL2 L y := by
  have hzc : ContinuousOn z (Icc 0 L) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hzc.abs
  let Z := |z r|
  have hZ : 0 ≤ Z := abs_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hMθ r hr)
  have hcurv : (∫ x in 0..L, |g₂ x|) ≤ (1+Z)*(Real.sqrt L*spatialL2 L y) := by
    calc
      _ ≤ ∫ x in 0..L, (1+Z)*|y x| := by
        apply integral_mono_on hL.le
        · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL.le]; exact hc.abs
        · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL.le]; exact continuousOn_const.mul hy.abs
        · intro x hx
          rw [heq x hx, abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hu : |z x| ≤ Z := hmax hx
          rw [abs_le] at hu ⊢
          constructor <;> linarith
      _ = (1+Z)*∫ x in 0..L, |y x| := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_abs_bound hL.le (uIcc_of_le hL.le ▸ hy)) (by linarith)
  have hTaylor := taylor_left_bound hL.le hz hg hc hr
  simp only [h₀,h₁,mul_zero,add_zero,sub_zero] at hTaylor
  have hvol : Z ≤ L*Real.sqrt L*spatialL2 L y*(1+Z) := by
    nlinarith only [hTaylor,mul_le_mul_of_nonneg_left hcurv hL.le]
  apply terminal_moment (M := 6*M*L) (Z := Z) (by positivity) hZ hsmall hvol
  unfold moment
  calc
    _ ≤ ∫ _ in (0:ℝ)..L, 6*M*(Z+Z^2) := by
      apply integral_mono_on hL.le
      · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hL.le]; fun_prop
      · exact intervalIntegrable_const
      · intro x hx
        have hxz : |z x| ≤ Z := hmax hx
        have hx2 : (z x)^2 ≤ Z^2 := by
          simpa using (sq_le_sq₀ (abs_nonneg _) hZ).mpr hxz
        have h1 := mul_le_mul hxz (hMθ x hx) (abs_nonneg _) hZ
        have h2 := mul_le_mul hx2 (hMθ x hx) (abs_nonneg _) (sq_nonneg Z)
        have h3 := mul_le_mul hx2 (hMw x hx) (abs_nonneg _) (sq_nonneg Z)
        have h4 : z x*θ₂ x ≤ |z x| * |θ₂ x| := by rw [← abs_mul]; exact le_abs_self _
        have h5 := mul_le_mul_of_nonneg_left (le_abs_self (θ₂ x)) (sq_nonneg (z x))
        have h6 := mul_le_mul_of_nonneg_left (neg_le_abs (w x)) (sq_nonneg (z x))
        nlinarith only [h1,h2,h3,h4,h5,h6,mul_nonneg (sq_nonneg Z) hM]
    _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring

end KdV.Estimates
