module

public import KdV.Control.Yosida
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Set NormedSpace
open scoped RealInnerProductSpace
namespace KdV

theorem ShiftFamily.yosida_velocity {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (f : IntervalL2 L) :
    ‖R.yosida r (R.yosidaEvolution r t (R.G f))‖ ≤ 2*‖f‖ := by
  have h : Commute (R.yosida r) (R.yosidaEvolution r t) := by
    apply Commute.exp_right
    change R.yosida r * (t • (-R.yosida r)) = (t • (-R.yosida r)) * R.yosida r
    apply ContinuousLinearMap.ext
    intro x
    change R.yosida r (t • (-(R.yosida r x))) = t • (-(R.yosida r (R.yosida r x)))
    rw [map_smul,map_neg]
  have he := DFunLike.congr_fun h.eq (R.G f)
  change R.yosida r (R.yosidaEvolution r t (R.G f)) =
    R.yosidaEvolution r t (R.yosida r (R.G f)) at he
  rw [he]
  apply (R.yosida_contraction hc hr ht _).trans
  rw [R.yosida_on_domain hr]
  linarith [norm_sub_le f (R.K r f),R.contract hr f]

/-- Strong approximation on the domain. The estimate is uniform on bounded
time intervals, even for two distinct positive regularization parameters. -/
theorem ShiftFamily.yosida_comparison {L : ℝ} (hc : Critical L) (R : ShiftFamily L)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) (f : IntervalL2 L) :
    ‖R.yosidaEvolution r t (R.G f) - R.yosidaEvolution s t (R.G f)‖^2 ≤
      16*(r⁻¹+s⁻¹)*‖f‖^2*t := by
  let z := fun a τ => R.yosidaEvolution a τ (R.G f)
  let v := fun a τ => R.yosida a (z a τ)
  let C := 16*(r⁻¹+s⁻¹)*‖f‖^2
  let E := fun τ => ‖z r τ-z s τ‖^2
  have der (τ : ℝ) : HasDerivAt E (2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫) τ :=
    ((R.yosida_deriv r τ _).sub (R.yosida_deriv s τ _)).norm_sq
  have upper (τ : ℝ) (hτ : 0 ≤ τ) : 2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫ ≤ C := by
    let U := v r τ
    let V := v s τ
    let Z := z r τ-z s τ
    let W := r⁻¹ • U-s⁻¹ • V
    have hmon := (operator_maximal_accretive hc).1 (R.yosida_pair hr (z r τ)) (R.yosida_pair hs (z s τ))
    have hm : 0 ≤ ⟪U-V,Z-W⟫ := by
      convert hmon using 2
      dsimp [U,V,Z,W,v]
      abel
    rw [inner_sub_right] at hm
    have hlow := real_inner_le_norm (-(U-V)) W
    rw [inner_neg_left,norm_neg] at hlow
    have hu := R.yosida_velocity hc hr hτ f
    have hv := R.yosida_velocity hc hs hτ f
    change ‖U‖ ≤ 2*‖f‖ at hu
    change ‖V‖ ≤ 2*‖f‖ at hv
    have hd : ‖U-V‖ ≤ 4*‖f‖ := by linarith [norm_sub_le U V]
    have hw : ‖W‖ ≤ (r⁻¹+s⁻¹)*(2*‖f‖) := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr.le))
        (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hs.le))
    have hprod := mul_le_mul hd hw (norm_nonneg _) (by positivity)
    change 2*⟪Z,-U-(-V)⟫ ≤ C
    rw [show -U-(-V) = -(U-V) by abel,inner_neg_right,real_inner_comm]
    dsimp [C]
    nlinarith only [hm,hlow,hprod]
  have hD (τ : ℝ) := (der τ).sub ((hasDerivAt_id τ).const_mul C)
  have hmono : AntitoneOn (fun τ => E τ-C*τ) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun τ _ => (hD τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hD τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [(hD τ).deriv]
    have := upper τ (interior_subset hτ)
    simpa using sub_nonpos.mpr this
  have H := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hz : E 0 = 0 := by simp [E,z,yosidaEvolution]
  dsimp only at H
  rw [hz,mul_zero,sub_zero] at H
  exact sub_nonpos.mp H

end KdV
