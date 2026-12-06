module

public import KdV.Estimates.IntegralBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set MeasureTheory intervalIntegral
namespace KdV.Estimates

noncomputable def spatialL2 (L : ℝ) (f : ℝ → ℝ) := Real.sqrt (∫ x in 0..L, (f x)^2)
noncomputable def spatialH1 (L : ℝ) (z g : ℝ → ℝ) :=
  Real.sqrt ((spatialL2 L z)^2+(spatialL2 L g)^2)

theorem spatialL2_sq {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    (spatialL2 L f)^2 = ∫ x in 0..L, (f x)^2 :=
  Real.sq_sqrt (integral_nonneg_of_forall hL (fun _ => sq_nonneg _))

theorem integral_abs_product_bound {L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (uIcc 0 L)) (hv : ContinuousOn v (uIcc 0 L)) :
    (∫ x in 0..L, |u x| * |v x|) ≤ spatialL2 L u * spatialL2 L v := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change _ ≤ (spatialL2 L u * spatialL2 L v)^2
  rw [mul_pow,spatialL2_sq hL,spatialL2_sq hL]
  simpa [sq_abs] using integral_product_square hL hu.abs hv.abs

theorem integral_abs_bound {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc 0 L)) :
    (∫ x in 0..L, |f x|) ≤ Real.sqrt L * spatialL2 L f := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change _ ≤ (Real.sqrt L * spatialL2 L f)^2
  rw [mul_pow,Real.sq_sqrt hL,spatialL2_sq hL]
  exact L1_square_le_L2_square hL hf

theorem sobolev_interval {L : ℝ} (hL : 0 < L) {z g : ℝ → ℝ}
    (hz : ∀ x ∈ Icc 0 L, HasDerivAt z (g x) x) (hg : ContinuousOn g (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |z x| ≤ (Real.sqrt L/L+2*Real.sqrt L)*spatialH1 L z g := by
  have hzc : ContinuousOn z (Icc 0 L) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hzU : ContinuousOn z (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have hgU : ContinuousOn g (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have hH : (spatialH1 L z g)^2 = (spatialL2 L z)^2+(spatialL2 L g)^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hzH : spatialL2 L z ≤ spatialH1 L z g :=
    le_of_sq_le_sq (by rw [hH]; linarith [sq_nonneg (spatialL2 L g)]) (Real.sqrt_nonneg _)
  have hgH : spatialL2 L g ≤ spatialH1 L z g :=
    le_of_sq_le_sq (by rw [hH]; linarith [sq_nonneg (spatialL2 L z)]) (Real.sqrt_nonneg _)
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le) hzc.abs
  have hm : L*|z r| ≤ ∫ t in 0..L, |z t| := by
    have hh := integral_mono_on (μ := volume) (f := fun _ => |z r|) (g := fun t => |z t|) hL.le
      intervalIntegrable_const hzU.abs.intervalIntegrable (fun t ht => hmin ht)
    simpa [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hm' : |z r| ≤ (Real.sqrt L/L)*spatialH1 L z g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [hm,integral_abs_bound hL.le hzU,
      mul_le_mul_of_nonneg_left hzH (Real.sqrt_nonneg L)]
  have variation (s : ℝ) (hs : s ∈ Icc 0 L) :
      |z s-z 0| ≤ Real.sqrt L*spatialH1 L z g := by
    have hsub : uIcc 0 s ⊆ Icc 0 L := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    rw [← integral_eq_sub_of_hasDerivAt (fun t ht => hz t (hsub ht))
      (hg.mono hsub).intervalIntegrable]
    calc
      _ ≤ ∫ t in 0..s, |g t| := abs_integral_le_integral_abs hs.1
      _ ≤ ∫ t in 0..L, |g t| := integral_mono_interval le_rfl hs.1 hs.2
        (ae_of_all _ (fun _ => abs_nonneg _)) hgU.abs.intervalIntegrable
      _ ≤ _ := (integral_abs_bound hL.le hgU).trans
        (mul_le_mul_of_nonneg_left hgH (Real.sqrt_nonneg _))
  have htri : |z x| ≤ |z x-z 0| + |z r-z 0| + |z r| := by
    calc
      _ = |(z x-z 0)+(z 0-z r)+z r| := by congr 1; ring
      _ ≤ _ := by
        simpa [abs_sub_comm (z 0) (z r)] using
          (abs_add_le ((z x-z 0)+(z 0-z r)) (z r)).trans
            (add_le_add_left (abs_add_le (z x-z 0) (z 0-z r)) _)
  linarith only [hm',variation x hx,variation r hr,htri]

/-- The full cubic error in (J'), measured in the spatial L² and H¹ norms. -/
theorem cubic_error {L M : ℝ} (hL : 0 < L) {w z y g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L)) (hy : ContinuousOn y (Icc 0 L))
    (hz : ∀ x ∈ Icc 0 L, HasDerivAt z (g x) x) (hg : ContinuousOn g (Icc 0 L))
    (hwM : ∀ x ∈ Icc 0 L, |w x| ≤ M) :
    |∫ x in 0..L, w x*z x*y x*g x| ≤
      (M*(Real.sqrt L/L+2*Real.sqrt L))*spatialL2 L y*(spatialH1 L z g)^2 := by
  let S := Real.sqrt L/L+2*Real.sqrt L
  let H := spatialH1 L z g
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwM 0 ⟨le_rfl,hL.le⟩)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hG : spatialL2 L g ≤ H := by
    apply le_of_sq_le_sq _ hH
    rw [show H^2 = (spatialL2 L z)^2+(spatialL2 L g)^2 from
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [sq_nonneg (spatialL2 L z)]
  have hzc : ContinuousOn z (Icc 0 L) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hgU : ContinuousOn g (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  have hyU : ContinuousOn y (uIcc 0 L) := by rwa [uIcc_of_le hL.le]
  calc
    _ ≤ ∫ x in 0..L, |w x*z x*y x*g x| := abs_integral_le_integral_abs hL.le
    _ ≤ ∫ x in 0..L, (M*S*H)*(|y x| * |g x|) := by
      apply integral_mono_on hL.le
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hL.le]; exact (((hw.mul hzc).mul hy).mul hg).abs
      · exact (continuousOn_const.mul (hyU.abs.mul hgU.abs)).intervalIntegrable
      · intro x hx
        simp only [abs_mul]; dsimp [H]
        have h := mul_le_mul (hwM x hx) (sobolev_interval hL hz hg hx) (abs_nonneg _) hM
        dsimp [S]
        nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg (y x)) (abs_nonneg (g x)))]
    _ = (M*S*H)*(∫ x in 0..L, |y x| * |g x|) := intervalIntegral.integral_const_mul _ _
    _ ≤ (M*S*H)*(spatialL2 L y * H) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hM hS) hH)
      exact (integral_abs_product_bound hL.le hyU hgU).trans
        (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _))
    _ = _ := by dsimp [S,H]; ring

end KdV.Estimates
