module

public import KdV.Spectrum.HigherJet
public import KdV.Spectrum.Direction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace KdV.Spectrum
open scoped ContDiff

/-- The real critical mode needed in Steps 1–4, for each allowed length. -/
structure IsCriticalMode (L : ℝ) (Θ : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Θ z.1 z.2)
  evolves : ∀ t x, deriv (fun s => Θ s x) t + deriv (Θ t) x + iteratedDeriv 3 (Θ t) x = 0
  dirichlet : ∀ t, Θ t 0 = 0 ∧ Θ t L = 0
  neumann : ∀ t, deriv (Θ t) 0 = 0 ∧ deriv (Θ t) L = 0
  curvature : 0 < iteratedDeriv 2 (Θ 0) 0 ∧ iteratedDeriv 2 (Θ 0) L < 0
  mean : 0 < ∫ x in 0..L, Θ 0 x
  differentiated : ∀ (j : ℕ) t x, deriv (fun s => iteratedDeriv j (Θ s) x) t +
    iteratedDeriv (j+1) (Θ t) x + iteratedDeriv (j+3) (Θ t) x = 0
  fluxTraces : ∀ t x, x = 0 ∨ x = L → iteratedDeriv 3 (Θ t) x = 0 ∧
    iteratedDeriv 2 (Θ t) x + iteratedDeriv 4 (Θ t) x = 0
  smoothJets : ∀ j, ContDiff ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv j (Θ z.1) z.2)

/-- Explicit real three-wave construction. No spectral existence premise is required. -/
theorem exists_critical_mode {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hc : (2*k+l)%3 ≠ 0) : ∃ Θ, IsCriticalMode (length k l) Θ := by
  obtain ⟨F⟩ := frequencies hk hl hc
  have ⟨hcθ,hsθ⟩ := phase_data hc
  rw [← F.phaseA] at hcθ hsθ
  obtain ⟨d,h0,hL,hmean⟩ := oriented_phase hcθ hsθ F.hp
  refine ⟨modeJet 0 F.a F.b F.c F.p d, mode_smooth .., mode_pde F.ha F.hb F.hc d,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact ⟨(boundary_jet F d t).1, (boundary_jet F d t).2.1⟩
  · intro t
    rw [(modeJet_x 0 _ _ _ _ _ _ _).deriv, (modeJet_x 0 _ _ _ _ _ _ _).deriv]
    exact ⟨(boundary_jet F d t).2.2.1, (boundary_jet F d t).2.2.2.1⟩
  · rw [modeJet_iterated]
    rcases (boundary_jet F d 0).2.2.2.2 with ⟨H0,HL⟩
    dsimp only at H0 HL
    rw [H0, HL]
    have ha := F.hab
    have hb := F.hbc
    have hV := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr (ha.trans hb))
    exact ⟨mul_pos hV h0, mul_neg_of_pos_of_neg hV hL⟩
  · have ha := F.hab
    have hb := F.hbc
    have hv : 0 < (F.b-F.a)*(F.c-F.b)*(F.c-F.a) := by
      exact mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr (ha.trans hb))
    have h := (eq_div_iff F.hp).mpr ((mul_comm _ _).trans (initial_mean F d))
    rw [h, mul_div_assoc]
    exact mul_pos hv hmean
  · intro j t x
    simp only [modeJet_iterated]
    exact jet_evolution F.ha F.hb F.hc j d t x
  · intro t x hx
    simpa only [modeJet_iterated] using higher_boundary F d t x hx
  · intro j
    simp only [modeJet_iterated, modeJet, mix, jet]
    fun_prop

theorem IsCriticalMode.scale {L : ℝ} {Θ : ℝ → ℝ → ℝ} (h : IsCriticalMode L Θ)
    {q : ℝ} (hq : 0 < q) : IsCriticalMode L (fun t x => q * Θ t x) := by
  refine ⟨contDiff_const.mul h.smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    simp only [deriv_const_mul_field, iteratedDeriv_const_mul_field]
    linear_combination q * h.evolves t x
  · intro t; simp [(h.dirichlet t).1, (h.dirichlet t).2]
  · intro t; simp [deriv_const_mul_field, (h.neumann t).1, (h.neumann t).2]
  · simp only [iteratedDeriv_const_mul_field]
    exact ⟨mul_pos hq h.curvature.1, mul_neg_of_pos_of_neg hq h.curvature.2⟩
  · rw [intervalIntegral.integral_const_mul]; exact mul_pos hq h.mean
  · intro j t x
    simp only [iteratedDeriv_const_mul_field, deriv_const_mul_field]
    linear_combination q * h.differentiated j t x
  · intro t x hx
    obtain ⟨h3,h24⟩ := h.fluxTraces t x hx
    simp only [iteratedDeriv_const_mul_field, h3, mul_zero, true_and]
    linear_combination q * h24
  · intro j
    simp only [iteratedDeriv_const_mul_field]
    exact contDiff_const.mul (h.smoothJets j)

/-- In particular the initial test direction can be chosen after the scale is fixed. -/
theorem IsCriticalMode.test_direction {L : ℝ} {Θ : ℝ → ℝ → ℝ} (h : IsCriticalMode L Θ)
    (hL : 0 < L) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioo 0 L ∧ (∫ x in 0..L, ψ x * Θ 0 x) = 1 ∧ ψ ≠ 0 := by
  apply normalized_direction hL _ h.mean.ne'
  exact h.smooth.continuous.comp (continuous_const.prodMk continuous_id)

end KdV.Spectrum
