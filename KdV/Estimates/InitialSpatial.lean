module

public import KdV.Estimates.TerminalSpatial
public import Mathlib.Tactic.LinearCombination
public import KdV.Estimates.Initial
public import KdV.Positivity.Affine
public import KdV.Positivity.Coercive

@[expose] public section

open Set MeasureTheory intervalIntegral
namespace KdV.Estimates

/-- Pointwise perturbation of the weighted square before integrating coercivity. -/
theorem perturb_point {c K q z h E : ℝ} (hc : 0 < c) (hq : |q| ≤ K)
    (he : |z-h| ≤ E) :
    q*h^2-c*h^2 ≤ q*z^2 - c/4*z^2 + (c/2+K+2*K^2/c)*E^2 := by
  have hK := (abs_nonneg q).trans hq
  have hE := (abs_nonneg _).trans he
  have he2 : (z-h)^2 ≤ E^2 := by simpa using (sq_le_sq₀ (abs_nonneg _) hE).mpr he
  have hQ2 : q^2 ≤ K^2 := by simpa using (sq_le_sq₀ (abs_nonneg _) hK).mpr hq
  have h1 := young_square hc h (-2*q*(z-h))
  have h2 : (-2*q*(z-h))^2/(2*c) = (2/c)*(q^2*(z-h)^2) := by ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hQ2 he2 (sq_nonneg _) (sq_nonneg _))
    (show 0 ≤ 2/c by positivity)
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp hq).1 (sq_nonneg (z-h))
  have h5 := mul_le_mul_of_nonneg_left he2 hK
  have h6 := mul_le_mul_of_nonneg_left he2 hc.le
  have h7 := mul_nonneg hc.le (sq_nonneg (h-(z-h)))
  linear_combination h1 + h3 + h4 + h5 + h6/2 + h7/4

/-- Quantitative lower bound for the true Q on a general function close to one affine h. -/
theorem quadratic_near_affine {c K L E : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    {q z h : ℝ → ℝ} (hqc : ContinuousOn q (uIcc 0 L))
    (hzc : ContinuousOn z (uIcc 0 L)) (hhc : ContinuousOn h (uIcc 0 L))
    (hq : ∀ x ∈ Icc 0 L, |q x| ≤ K) (he : ∀ x ∈ Icc 0 L, |z x-h x| ≤ E)
    (ha : c*(spatialL2 L h)^2 ≤ ∫ x in 0..L, q x*(h x)^2) :
    c/4*(spatialL2 L z)^2-(c/2+K+2*K^2/c)*L*E^2 ≤ ∫ x in 0..L, q x*(z x)^2 := by
  let F := c/2+K+2*K^2/c
  have hleft : IntervalIntegrable (fun x => q x*(h x)^2) volume 0 L :=
    (hqc.mul (hhc.pow 2)).intervalIntegrable
  have hright : IntervalIntegrable (fun x => q x*(z x)^2) volume 0 L :=
    (hqc.mul (hzc.pow 2)).intervalIntegrable
  have hhc' : IntervalIntegrable (fun x => c*(h x)^2) volume 0 L :=
    (continuousOn_const.mul (hhc.pow 2)).intervalIntegrable
  have hzc' : IntervalIntegrable (fun x => (c/4)*(z x)^2) volume 0 L :=
    (continuousOn_const.mul (hzc.pow 2)).intervalIntegrable
  have hp := integral_mono_on (μ := volume) (f := fun x => q x*(h x)^2-c*(h x)^2)
    (g := fun x => q x*(z x)^2-c/4*(z x)^2+F*E^2) hL (hleft.sub hhc')
    ((hright.sub hzc').add intervalIntegrable_const)
    (fun x hx => perturb_point hc (hq x hx) (he x hx))
  rw [integral_sub hleft hhc',integral_add (hright.sub hzc') intervalIntegrable_const,
    integral_sub hright hzc',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hp
  simp only [sub_zero,smul_eq_mul] at hp
  rw [spatialL2_sq hL] at ha ⊢
  dsimp [F] at hp
  linarith

/-- The linear part of the initial moment. The unit pairing is the paper's normalization. -/
theorem initial_linear_pairing {L ρ : ℝ} {z g d θ θ₁ θ₂ ψ : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (hθ₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x)
    (hθ₂ : ContinuousOn θ₂ (uIcc 0 L))
    (hz : ∀ x ∈ uIcc 0 L, HasDerivAt z (g x) x)
    (hg : ∀ x ∈ uIcc 0 L, HasDerivAt g (d x) x)
    (hd : ContinuousOn d (uIcc 0 L)) (hψ : ContinuousOn ψ (uIcc 0 L))
    (ha : θ 0 = 0) (hb : θ L = 0) (hc : θ₁ 0 = 0) (he : θ₁ L = 0)
    (hsp : ∀ x ∈ uIcc 0 L, d x = (1-z x/6)*ρ*ψ x)
    (hpair : (∫ x in 0..L, ψ x*θ x) = 1) :
    (∫ x in 0..L, 6*z x*θ₂ x) = 6*ρ-ρ*∫ x in 0..L, ψ x*θ x*z x := by
  have hθc : ContinuousOn θ (uIcc 0 L) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hzc : ContinuousOn z (uIcc 0 L) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  calc
    _ = 6*(∫ x in 0..L, θ₂ x*z x) := by
      rw [← intervalIntegral.integral_const_mul]; exact integral_congr (fun x _ => by ring)
    _ = 6*(∫ x in 0..L, θ x*d x) := by rw [Positivity.clamped_ibp_twice hθ hθ₁ hz hg hθ₂ hd ha hb hc he]
    _ = ∫ x in 0..L, 6*ρ*(ψ x*θ x)-ρ*(ψ x*θ x*z x) := by
      rw [← intervalIntegral.integral_const_mul]; exact integral_congr (fun x hx => by rw [hsp x hx]; ring)
    _ = _ := by
      have h1 : IntervalIntegrable (fun x => 6*ρ*(ψ x*θ x)) volume 0 L :=
        (continuousOn_const.mul (hψ.mul hθc)).intervalIntegrable
      have h2 : IntervalIntegrable (fun x => ρ*(ψ x*θ x*z x)) volume 0 L :=
        (continuousOn_const.mul ((hψ.mul hθc).mul hzc)).intervalIntegrable
      rw [integral_sub h1 h2,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,hpair,mul_one]

theorem curvature_initial {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) {z d ψ : ℝ → ℝ}
    (hzc : ContinuousOn z (uIcc 0 L)) (hψ : ContinuousOn ψ (uIcc 0 L))
    (hd : ContinuousOn d (uIcc 0 L)) (hsp : ∀ x ∈ uIcc 0 L, d x = (1-z x/6)*ρ*ψ x) :
    (∫ x in 0..L, |d x|) ≤ ((Real.sqrt L+1)*spatialL2 L ψ)*ρ*(1+spatialL2 L z) := by
  have h1 : IntervalIntegrable (fun x => |ψ x|) volume 0 L := hψ.abs.intervalIntegrable
  have h2 : IntervalIntegrable (fun x => |z x| * |ψ x|) volume 0 L :=
    (hzc.abs.mul hψ.abs).intervalIntegrable
  calc
    _ ≤ ∫ x in 0..L, ρ*(|ψ x| + |z x| * |ψ x|) := by
      apply integral_mono_on hL hd.abs.intervalIntegrable ((h1.add h2).const_mul ρ)
      intro x hx
      rw [hsp x (uIcc_of_le hL ▸ hx),abs_mul,abs_mul,abs_of_nonneg hρ]
      have hb : |1-z x/6| ≤ 1+|z x| := by
        rw [abs_le]; constructor <;> linarith [le_abs_self (z x),neg_le_abs (z x),abs_nonneg (z x)]
      nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hρ (abs_nonneg (ψ x)))]
    _ = ρ*((∫ x in 0..L, |ψ x|)+(∫ x in 0..L, |z x| * |ψ x|)) := by
      rw [intervalIntegral.integral_const_mul,integral_add h1 h2]
    _ ≤ ρ*(Real.sqrt L*spatialL2 L ψ+spatialL2 L z*spatialL2 L ψ) :=
      mul_le_mul_of_nonneg_left (add_le_add (integral_abs_bound hL hψ)
        (integral_abs_product_bound hL hzc hψ)) hρ
    _ ≤ _ := by
      have hP : 0 ≤ spatialL2 L ψ := Real.sqrt_nonneg _
      have hZ : 0 ≤ spatialL2 L z := Real.sqrt_nonneg _
      nlinarith only [mul_nonneg hρ hP,
        mul_nonneg (mul_nonneg (mul_nonneg hρ hP) hZ) (Real.sqrt_nonneg L)]

noncomputable def initialLoss (L c K : ℝ) (ψ : ℝ → ℝ) :=
  ((c/2+K+2*K^2/c)*L^3)*((Real.sqrt L+1)*spatialL2 L ψ)^2

/-- The true initial moment. The affine hypothesis follows from affine_Q and
affine_norm_coercive. The small-amplitude conditions involve only fixed data. -/
theorem initial_spatial {L c K ρ : ℝ} (hL : 0 < L) (hc : 0 < c) (hρ : 0 ≤ ρ)
    {z g d θ θ₁ θ₂ ψ w : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (hθ₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x)
    (hθ₂ : ContinuousOn θ₂ (uIcc 0 L)) (hw : ContinuousOn w (uIcc 0 L))
    (hz : ∀ x ∈ uIcc 0 L, HasDerivAt z (g x) x) (hg : ∀ x ∈ uIcc 0 L, HasDerivAt g (d x) x)
    (hd : ContinuousOn d (uIcc 0 L)) (hψ : ContinuousOn ψ (uIcc 0 L))
    (ha : θ 0 = 0) (hb : θ L = 0) (h₀ : θ₁ 0 = 0) (h₁ : θ₁ L = 0)
    (hsp : ∀ x ∈ uIcc 0 L, d x = (1-z x/6)*ρ*ψ x)
    (hpair : (∫ x in 0..L, ψ x*θ x) = 1)
    (hK : ∀ x ∈ Icc 0 L, |θ₂ x/2-w x| ≤ K)
    (hAff : ∀ a b : ℝ, c*(∫ x in 0..L, (a+b*x)^2) ≤ ∫ x in 0..L, (θ₂ x/2-w x)*(a+b*x)^2)
    (hsmall₁ : 2*initialLoss L c K ψ*ρ^2 ≤ (c/4)/2)
    (hsmall₂ : (2*initialLoss L c K ψ+(spatialL2 L (fun x => ψ x*θ x))^2/(2*(c/4)))*ρ ≤ 1) :
    5*ρ ≤ moment L z θ₂ w := by
  let q := fun x => θ₂ x/2-w x
  let a := z 0
  let b := g 0
  let h := fun x => a+b*x
  let D := ∫ x in 0..L, |d x|
  let N := spatialL2 L z
  let Q := ∫ x in 0..L, q x*(z x)^2
  let F := c/2+K+2*K^2/c
  let B := (Real.sqrt L+1)*spatialL2 L ψ
  let M := spatialL2 L (fun x => ψ x*θ x)
  have hqc : ContinuousOn q (uIcc 0 L) := by dsimp [q]; fun_prop
  have hzc : ContinuousOn z (uIcc 0 L) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hθc : ContinuousOn θ (uIcc 0 L) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (uIcc 0 L) := by dsimp [h]; fun_prop
  have hD : 0 ≤ D := integral_nonneg_of_forall hL.le (fun _ => abs_nonneg _)
  have hK' : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl,hL.le⟩)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hE : 0 ≤ initialLoss L c K ψ := mul_nonneg (mul_nonneg hF (pow_nonneg hL.le 3)) (sq_nonneg _)
  have hTaylor (x : ℝ) (hx : x ∈ Icc 0 L) : |z x-h x| ≤ L*D := by
    have hh := taylor_left_bound hL.le (uIcc_of_le hL.le ▸ hz)
      (uIcc_of_le hL.le ▸ hg) (uIcc_of_le hL.le ▸ hd) hx
    simpa [h,a,b,mul_comm (g 0) x] using hh
  have hA : c*(spatialL2 L h)^2 ≤ ∫ x in 0..L, q x*(h x)^2 := by
    rw [spatialL2_sq hL.le]; exact hAff a b
  have hP := quadratic_near_affine hc hL.le hqc hzc hhc hK hTaylor hA
  have hC := curvature_loss hD (curvature_initial hL.le hρ hzc hψ hd hsp)
    (mul_nonneg hF (pow_nonneg hL.le 3))
  have hQ : c/4*N^2 - initialLoss L c K ψ*ρ^2*(1+N)^2 ≤ Q := by
    change c/4*N^2-F*L*(L*D)^2 ≤ Q at hP
    change (F*L^3)*D^2 ≤ initialLoss L c K ψ*ρ^2*(1+N)^2 at hC
    nlinarith only [hP,hC]
  have hlin := initial_linear_pairing hθ hθ₁ hθ₂ hz hg hd hψ ha hb h₀ h₁ hsp hpair
  have hJ : moment L z θ₂ w = 6*ρ-ρ*(∫ x in 0..L, ψ x*θ x*z x)+Q := by
    unfold moment
    calc
      _ = ∫ x in 0..L, 6*z x*θ₂ x+q x*(z x)^2 := integral_congr (fun x _ => by dsimp [q]; ring)
      _ = _ := by
        have hl : IntervalIntegrable (fun x => 6*z x*θ₂ x) volume 0 L :=
          ((continuousOn_const.mul hzc).mul hθ₂).intervalIntegrable
        have hr : IntervalIntegrable (fun x => q x*(z x)^2) volume 0 L :=
          (hqc.mul (hzc.pow 2)).intervalIntegrable
        rw [integral_add hl hr,hlin]
  have hcross : (∫ x in 0..L, ψ x*θ x*z x) ≤ M*N := by
    calc
      _ ≤ |∫ x in 0..L, ψ x*θ x*z x| := le_abs_self _
      _ ≤ ∫ x in 0..L, |ψ x*θ x*z x| := abs_integral_le_integral_abs hL.le
      _ = ∫ x in 0..L, |ψ x*θ x| * |z x| := integral_congr (fun _ _ => abs_mul ..)
      _ ≤ _ := integral_abs_product_bound hL.le (hψ.mul hθc) hzc
  apply initial_five hρ hsmall₂
  apply initial_moment (c := c/4) (M := M) (Z := N) (Q := Q) (by positivity) hE hsmall₁ hQ
  linarith only [hJ,mul_le_mul_of_nonneg_left hcross hρ]

end KdV.Estimates
