module

public import KdV.Control.LinearMultiplier
public import KdV.Estimates.Sobolev
public import KdV.Estimates.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set intervalIntegral
open KdV.Estimates
namespace KdV

private theorem norm_slice_cont {L : ℝ} {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => spatialL2 L (f t)) := by
  apply Real.continuous_sqrt.comp
  have h' : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := hf
  exact continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => (f t x)^2)
    (by change Continuous (fun p : ℝ × ℝ => (f p.1 p.2)^2); fun_prop) _ _

private theorem weighted_pair_upper {L W : ℝ} (hL : 0 ≤ L) {w y f : ℝ → ℝ}
    (hw : Continuous w) (hy : Continuous y) (hf : Continuous f)
    (hW : ∀ x ∈ Icc 0 L, |w x| ≤ W) :
    (∫ x in 0..L, 2*w x*y x*f x) ≤ 2*W*spatialL2 L y*spatialL2 L f := by
  have hW' : 0 ≤ W := (abs_nonneg _).trans (hW 0 ⟨le_rfl,hL⟩)
  calc
    _ ≤ ∫ x in 0..L, (2*W)*(|y x| * |f x|) := by
      apply integral_mono_on hL (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      have h := le_abs_self (2*w x*y x*f x)
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      nlinarith only [h,mul_le_mul_of_nonneg_right (hW x hx) (mul_nonneg (abs_nonneg (y x)) (abs_nonneg (f x)))]
    _ = (2*W)*(∫ x in 0..L, |y x| * |f x|) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc (2*W)]; exact mul_le_mul_of_nonneg_left
        (integral_abs_product_bound hL hy.continuousOn hf.continuousOn) (by positivity)

/-- Integration of a derivative inequality up to any closed time endpoint. -/
private theorem integrate_rate_le {F r m : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt F (r s) s)
    (hm : Continuous m) (hle : ∀ s ∈ Icc 0 t, r s ≤ m s) :
    F t-F 0 ≤ ∫ s in 0..t, m s := by
  let H := fun b => (∫ s in 0..b, m s)-F b
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt H (m s-r s) s :=
    (integral_hasDerivAt_right (hm.intervalIntegrable _ _) hm.stronglyMeasurable.stronglyMeasurableAtFilter
      hm.continuousAt).sub (hd s hs)
  have he := moment_endpoint ht (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le,hs.2.le⟩) (fun s hs => sub_nonneg.mpr (hle s ⟨hs.1.le,hs.2.le⟩))
  simp only [H,intervalIntegral.integral_same] at he
  linarith

/-- One common nonnegative number bounds all classical states. The source is
measured by its Bochner L¹ₜL²ₓ norm and the Neumann input by its L²ₜ norm. -/
theorem linear_energy_sup {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (Y : Moment.ClassicalField L) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    spatialL2 L (Y.val s) ≤ 2*(spatialL2 L (Y.val 0)+spatialL2 T (fun t => Y.dx t L)+
      ∫ t in 0..T, spatialL2 L (f t)) := by
  let a := fun t => spatialL2 L (Y.val t)
  let b := fun t => spatialL2 L (f t)
  let u := fun t => Y.dx t L
  let U := spatialL2 T u
  let B := ∫ t in 0..T, b t
  have hc : Continuous a := norm_slice_cont Y.cont
  have hb : Continuous b := norm_slice_cont hf
  have hu : Continuous u := hx.comp (f := fun t : ℝ => (t,L)) (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.continuousOn
  let A := a r
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hB : 0 ≤ B := integral_nonneg_of_forall hT (fun _ => Real.sqrt_nonneg _)
  have ha0 : 0 ≤ a 0 := Real.sqrt_nonneg _
  let E := fun t => ∫ x in 0..L, (Y.val t x)^2
  let D := fun t => (u t)^2-(Y.dx t 0)^2 + ∫ x in 0..L, 2*Y.val t x*f t x
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E (D t) t := by
    simpa [D,E,u] using linear_multiplier Y 1 0 (f t)
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (eqn t ht) (bc t ht).1 (bc t ht).2
  have hrate (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ (u t)^2+2*A*b t := by
    have hc' := weighted_pair_upper hL (w := fun _ => 1) continuous_const
      (Y.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (W := 1) (by simp)
    simp only [mul_one] at hc'
    have h := mul_le_mul_of_nonneg_right (hmax ht) (show 0 ≤ b t from Real.sqrt_nonneg _)
    change a t*b t ≤ A*b t at h
    change (∫ x in 0..L, 2*Y.val t x*f t x) ≤ 2*a t*b t at hc'
    dsimp only [D]; nlinarith only [h,hc',sq_nonneg (Y.dx t 0)]
  let m := fun t => (u t)^2+2*A*b t
  have hm : Continuous m := (hu.pow 2).add (continuous_const.mul hb)
  have hft := integrate_rate_le hr.1 (fun t ht => hd t ⟨ht.1,ht.2.trans hr.2⟩)
    hm (fun t ht => hrate t ⟨ht.1,ht.2.trans hr.2⟩)
  have hmajor : (∫ t in 0..r, m t) ≤ ∫ t in 0..T, m t := integral_mono_interval le_rfl hr.1 hr.2
    (ae_of_all _ (fun t => add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))))
    (hm.intervalIntegrable 0 T)
  have hconst : (∫ t in 0..T, m t) = U^2+2*A*B := by
    dsimp only [m,U,B]
    rw [integral_add (f := fun t => (u t)^2) (g := fun t => 2*A*b t) ((hu.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hb).intervalIntegrable 0 T),intervalIntegral.integral_const_mul,spatialL2_sq hT]
  have hE (t : ℝ) : (a t)^2 = E t := spatialL2_sq hL _
  have hsquare : A^2 ≤ (a 0)^2+U^2+2*A*B := by
    change a r^2 ≤ _
    linarith only [hft,hmajor,hconst,hE 0,hE r]
  have hsmall : A-B ≤ a 0+U+B := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsquare,mul_nonneg ha0 hU,mul_nonneg ha0 hB,mul_nonneg hU hB]
  change a s ≤ 2*(a 0+U+B)
  have hlast : a s ≤ A := hmax hs
  linarith

/-- Linear estimate for both terms in the paper's energy norm, uniform for
0≤T≤1. In particular, the input volume force only needs its L¹ in time norm. -/
theorem linear_energy_estimate {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (Y : Moment.ClassicalField L) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0) :
    ∀ t ∈ Icc 0 T, spatialL2 L (Y.val t) + spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)) ≤
      (2+Real.sqrt ((16+6*L)/3))*(spatialL2 L (Y.val 0)+spatialL2 T (fun s => Y.dx s L)+
        ∫ s in 0..T, spatialL2 L (f s)) := by
  let a := fun t => spatialL2 L (Y.val t)
  let b := fun t => spatialL2 L (f t)
  let g := fun t => spatialL2 L (Y.dx t)
  let u := fun t => Y.dx t L
  let U := spatialL2 T u
  let B := ∫ t in 0..T, b t
  let N := a 0 + U + B
  let G := ∫ t in 0..T, (g t)^2
  let Q := fun t => ∫ x in 0..L, x*(Y.val t x)^2
  have ha : Continuous a := norm_slice_cont Y.cont
  have hb : Continuous b := norm_slice_cont hf
  have hg : Continuous g := norm_slice_cont hx
  have hu : Continuous u := hx.comp (f := fun t : ℝ => (t,L)) (continuous_id.prodMk continuous_const)
  have ha0 : 0 ≤ a 0 := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hB : 0 ≤ B := integral_nonneg_of_forall hT (fun _ => Real.sqrt_nonneg _)
  have hN : 0 ≤ N := add_nonneg (add_nonneg ha0 hU) hB
  have hsup (s : ℝ) (hs : s ∈ Icc 0 T) : a s ≤ 2*N :=
    linear_energy_sup hL hT Y f hf hx eqn bc hs
  have hsup₂ (s : ℝ) (hs : s ∈ Icc 0 T) : (a s)^2 ≤ (2*N)^2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (hsup s hs)
  have hQT : 0 ≤ Q T := integral_nonneg hL (fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  have hQ₀ : Q 0 ≤ L*(a 0)^2 := by
    rw [spatialL2_sq hL,←intervalIntegral.integral_const_mul]
    apply integral_mono_on hL
    · apply Continuous.intervalIntegrable
      exact continuous_id.mul ((Y.cont.comp (f := fun x : ℝ => ((0:ℝ),x))
        (continuous_const.prodMk continuous_id)).pow 2)
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((Y.cont.comp (f := fun x : ℝ => ((0:ℝ),x))
        (continuous_const.prodMk continuous_id)).pow 2)
    · intro x hx; exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  let P := fun t => ∫ x in 0..L, 2*x*Y.val t x*f t x
  let rate := fun t => (a t)^2-3*(g t)^2+L*(u t)^2+P t
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Q (rate t) t := by
    have hy := Y.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
    have hg' := Y.contX t
    have hq := linear_multiplier Y 0 1 (f t)
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (eqn t ht) (bc t ht).1 (bc t ht).2
    simp only [zero_add,one_mul,zero_mul,sub_zero] at hq
    have hi : IntervalIntegrable (fun x => 3*(Y.dx t x)^2) volume 0 L :=
      (continuous_const.mul (hg'.pow 2)).intervalIntegrable _ _
    rw [integral_sub (f := fun x => (Y.val t x)^2) ((hy.pow 2).intervalIntegrable _ _) hi,intervalIntegral.integral_const_mul] at hq
    dsimp only [rate,a,g,u,P,Q]
    rw [spatialL2_sq hL,spatialL2_sq hL]
    exact hq
  have herr (t : ℝ) (ht : t ∈ Icc 0 T) : P t ≤ 4*L*N*b t := by
    have he := weighted_pair_upper hL (w := id) continuous_id
      (Y.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)) (W := L)
      (fun x hx => by simpa only [id_eq,abs_of_nonneg hx.1] using hx.2)
    change P t ≤ 2*L*a t*b t at he
    nlinarith only [he,mul_le_mul_of_nonneg_right (hsup t ht)
      (mul_nonneg hL (show 0 ≤ b t from Real.sqrt_nonneg _))]
  let m := fun t => ((2*N)^2+L*(u t)^2)+(4*L*N)*b t - 3*(g t)^2
  have hm : Continuous m :=
    ((continuous_const.add (continuous_const.mul (hu.pow 2))).add
      (continuous_const.mul hb)).sub (continuous_const.mul (hg.pow 2))
  have hft := integrate_rate_le hT hder hm (by
    intro t ht; dsimp only [rate,m]; linarith only [hsup₂ t ht,herr t ht])
  have hInt : (∫ t in 0..T, m t) = T*(2*N)^2 + L*U^2 + (4*L*N)*B - 3*G := by
    let c := (2*N)^2
    have hi₁ : IntervalIntegrable (fun _ : ℝ => c) volume 0 T := intervalIntegrable_const
    have hi₂ : IntervalIntegrable (fun t => L*(u t)^2) volume 0 T :=
      (continuous_const.mul (hu.pow 2)).intervalIntegrable _ _
    have hi₃ : IntervalIntegrable (fun t => (4*L*N)*b t) volume 0 T :=
      (continuous_const.mul hb).intervalIntegrable _ _
    have hi₄ : IntervalIntegrable (fun t => 3*(g t)^2) volume 0 T :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
    dsimp only [m,U,G,B]
    rw [integral_sub ((hi₁.add hi₂).add hi₃) hi₄,integral_add (hi₁.add hi₂) hi₃,
      integral_add hi₁ hi₂,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,spatialL2_sq hT]
    simp only [sub_zero,smul_eq_mul,c]
  have hTN := mul_le_mul_of_nonneg_right hT₁ (sq_nonneg (2*N))
  have hUs : U^2 ≤ N^2 := (sq_le_sq₀ hU hN).mpr (by dsimp [N]; linarith)
  have hU0 : (a 0)^2 ≤ N^2 := (sq_le_sq₀ ha0 hN).mpr (by dsimp [N]; linarith)
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hG : 3*G ≤ (4+6*L)*N^2 := by
    nlinarith only [hft,hInt,hQ₀,hQT,hTN,mul_le_mul_of_nonneg_left hUs hL,
      mul_le_mul_of_nonneg_left hU0 hL,mul_le_mul_of_nonneg_left hBN (mul_nonneg hL hN)]
  have hA : (∫ t in 0..T, (a t)^2) ≤ 4*N^2 := by
    have h₁ := integral_mono_on (μ := volume) (f := fun t => (a t)^2) (g := fun _ => (2*N)^2)
      hT ((ha.pow 2).intervalIntegrable 0 T) intervalIntegrable_const hsup₂
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₁
    nlinarith only [h₁,hTN]
  have hH : (spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)))^2 =
      (∫ t in 0..T, (a t)^2)+G := by
    rw [spatialL2_sq hT]
    calc
      _ = ∫ t in 0..T, (a t)^2+(g t)^2 :=
        integral_congr (fun t _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = _ := integral_add ((ha.pow 2).intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)
  have hH₁ : spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)) ≤
      Real.sqrt ((16+6*L)/3)*N := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hN)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [hH,hG,hA]
  intro t ht
  change a t + _ ≤ (2+Real.sqrt ((16+6*L)/3))*N
  linarith only [hsup t ht,hH₁]

end KdV
