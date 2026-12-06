module

public import KdV.Paper.ModeData

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace KdV

private theorem continuous_at_endpoint (v : ℝ → ℝ → ℝ)
    (h : Continuous (fun z : ℝ × ℝ => v z.1 z.2)) (e : ℝ) :
    Continuous (fun t => v t e) := by
  have hv : Continuous (fun t : ℝ => (t,e)) := continuous_id.prodMk continuous_const
  exact h.comp hv

private theorem smooth_at_time (v : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ ∞ (fun z : ℝ × ℝ => v z.1 z.2)) (t : ℝ) :
    ContDiff ℝ ∞ (v t) := by
  have hv : ContDiff ℝ ∞ (fun x : ℝ => (t,x)) := contDiff_const.prodMk contDiff_id
  exact h.comp hv

private theorem det_of_positive {A B C : ℝ} (hA : 0 < A)
    (hf : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < Positivity.boundaryForm A B C x y) :
    B^2 < A*C := by
  have hv := hf (-B) A (.inr hA.ne')
  have he : Positivity.boundaryForm A B C (-B) A = A*(A*C-B^2) := by
    unfold Positivity.boundaryForm; ring
  exact sub_pos.mp (pos_of_mul_pos_right (he ▸ hv) hA.le)

private theorem state_ne_of_pair {L : ℝ} (hL : 0 < L) (ψ : SmoothInput L) (v : ℝ → ℝ)
    (h : (∫ x in 0..L, ψ x * v x) = 1) : testState ψ ≠ 0 := by
  intro he
  have hzero := (smooth_memLp ψ).coeFn_toLp.symm
  change ⇑ψ =ᵐ[intervalMeasure L] ⇑(testState ψ) at hzero
  rw [he] at hzero
  have H := hzero.trans (Lp.coeFn_zero ..)
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h
  have eq0 : (∫ x in Ioo 0 L, ψ x * v x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [H] with x hx
    simp [hx]
  linarith

theorem modeSetup_of_mode {L : ℝ} (hL : 0 < L) {Θ : ℝ → ℝ → ℝ}
    (h : Spectrum.IsCriticalMode L Θ) : Nonempty (ModeSetup L) := by
  obtain ⟨s, hs, hleft, hright, hm⟩ := Positivity.exists_common_scale hL h.curvature.1
    (neg_pos.mpr h.curvature.2) h.mean
  let θ := fun t x => s * Θ t x
  have hθ : Spectrum.IsCriticalMode L θ := h.scale hs
  let V : ℝ → ℝ → ℝ := fun t x => iteratedDeriv 2 (θ t) x
  have hc := continuous_at_endpoint V (hθ.smoothJets 2).continuous
  have w0 : Moment.weight L 0 0 = -(2/3 : ℝ) := by simp [Moment.weight]
  have wL : Moment.weight L 0 L = (1/3 : ℝ) := by simp [Moment.weight, hL.ne']; norm_num
  have wcont (e : ℝ) : Continuous (fun t => Moment.weight L t e) := by
    unfold Moment.weight; fun_prop
  have hl : 0 < -Moment.weight L 0 0 := by rw [w0]; norm_num
  have hr : 0 < Moment.weight L 0 L := by rw [wL]; norm_num
  have dL : (1/L)^2 < (-Moment.weight L 0 0) * (V 0 0 + Moment.weight L 0 0) := by
    apply det_of_positive hl
    simpa [V, θ, w0, sub_eq_add_neg] using hleft
  have dR : (-1/L)^2 < Moment.weight L 0 L * (-(V 0 L + Moment.weight L 0 L)) := by
    apply det_of_positive hr
    simpa [V, θ, wL, sub_eq_add_neg, add_comm] using hright
  obtain ⟨tl, htl, hlall⟩ := Positivity.boundary_short_time
    ((wcont 0).neg.continuousAt) (continuousAt_const (y := 1/L))
    (((hc 0).add (wcont 0)).continuousAt) hl dL
  obtain ⟨tr, htr, hrall⟩ := Positivity.boundary_short_time
    ((wcont L).continuousAt) (continuousAt_const (y := -1/L))
    (((hc L).add (wcont L)).neg.continuousAt) hr dR
  obtain ⟨g,hg,hcg,hsg,hn,_⟩ := hθ.test_direction hL
  let ψ : SmoothInput L := ⟨g,hg,hcg,hsg⟩
  let T₀ := min 1 (min tl tr)
  refine ⟨⟨θ,hθ,T₀,lt_min (by norm_num) (lt_min htl htr),min_le_left ..,
    ψ,state_ne_of_pair hL ψ (θ 0) hn,hn,?_,?_,?_,?_⟩⟩
  · intro t ht; exact hlall t ⟨ht.1,ht.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
  · intro t ht; exact hrall t ⟨ht.1,ht.2.trans ((min_le_right ..).trans (min_le_right ..))⟩
  · simpa [θ, intervalIntegral.integral_const_mul] using hm
  · intro a b
    have hslice (j : ℕ) := smooth_at_time (fun t => iteratedDeriv j (θ t)) (hθ.smoothJets j) 0
    have h0 (x : ℝ) : HasDerivAt (θ 0) (deriv (θ 0) x) x := by
      exact ((by simpa using hslice 0 : ContDiff ℝ ∞ (θ 0)).differentiable (by decide) x).hasDerivAt
    have h1 (x : ℝ) : HasDerivAt (deriv (θ 0)) (iteratedDeriv 2 (θ 0) x) x := by
      rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((by simpa [iteratedDeriv_one] using hslice 1 :
        ContDiff ℝ ∞ (deriv (θ 0))).differentiable (by decide) x).hasDerivAt
    simpa [Moment.weight] using Positivity.affine_Q hL.ne' (fun x _ => h0 x)
      (fun x _ => h1 x) (hslice 2).continuous.continuousOn
      (hθ.dirichlet 0).1 (hθ.dirichlet 0).2 (hθ.neumann 0).1 (hθ.neumann 0).2 a b

theorem modeSetup_of_critical {L : ℝ} (h : Critical L) : Nonempty (ModeSetup L) := by
  obtain ⟨k,l,hk,hl,hc,rfl⟩ := h
  obtain ⟨Θ,hΘ⟩ := Spectrum.exists_critical_mode hk hl hc
  exact modeSetup_of_mode (Spectrum.length_pos hk) hΘ

end KdV
