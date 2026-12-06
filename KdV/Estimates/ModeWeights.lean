module

public import KdV.Paper.ModeData
public import KdV.Moment.PaperDerivative

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace KdV.ModeSetup

abbrev jet {L : ℝ} (S : ModeSetup L) (n : ℕ) (t x : ℝ) := iteratedDeriv n (S.mode t) x

theorem jet_cont {L : ℝ} (S : ModeSetup L) (n : ℕ) :
    Continuous (Function.uncurry (S.jet n)) := (S.isMode.smoothJets n).continuous

theorem jet_x {L : ℝ} (S : ModeSetup L) (n : ℕ) (t x : ℝ) :
    HasDerivAt (S.jet n t) (S.jet (n+1) t x) x := by
  have h : ContDiff ℝ ∞ (S.jet n t) := (S.isMode.smoothJets n).comp (contDiff_const.prodMk contDiff_id)
  change HasDerivAt (iteratedDeriv n (S.mode t)) (iteratedDeriv (n+1) (S.mode t) x) x
  rw [iteratedDeriv_succ]
  exact (h.differentiable (by decide) x).hasDerivAt

private theorem smooth_time_slice (F : ℝ → ℝ → ℝ) (h : ContDiff ℝ ∞ (Function.uncurry F)) (x : ℝ) :
    ContDiff ℝ ∞ (fun t => F t x) := h.comp (f := fun t : ℝ => (t,x)) (contDiff_id.prodMk contDiff_const)

theorem time_jet {L : ℝ} (S : ModeSetup L) (t x : ℝ) :
    HasDerivAt (fun s => S.jet 2 s x) (-(S.jet 3 t x+S.jet 5 t x)) t := by
  have hc := smooth_time_slice (S.jet 2) (S.isMode.smoothJets 2) x
  have he := S.isMode.differentiated 2 t x
  change deriv (fun v => S.jet 2 v x) t + S.jet 3 t x + S.jet 5 t x = 0 at he
  rw [add_assoc] at he
  rw [← eq_neg_of_add_eq_zero_left he]
  exact (hc.differentiable (by decide) t).hasDerivAt

def curvatureField {L : ℝ} (S : ModeSetup L) : Moment.ClassicalField L where
  val := S.jet 2
  dt := fun t x => -(S.jet 3 t x+S.jet 5 t x)
  dx := S.jet 3
  dxx := S.jet 4
  dxxx := S.jet 5
  time := fun t x _ => time_jet S t x
  space := fun t x _ => ⟨S.jet_x 2 t x,S.jet_x 3 t x,S.jet_x 4 t x⟩
  cont := S.jet_cont 2
  contT := ((S.jet_cont 3).add (S.jet_cont 5)).neg
  contX := fun t => (S.jet_cont 3).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  contXXX := fun t => (S.jet_cont 5).comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)

theorem weight_bound {L : ℝ} (S : ModeSetup L) :
    ∃ M > 0, ∀ t ∈ Icc 0 S.T₀, ∀ x ∈ Icc 0 L,
      |S.jet 2 t x| ≤ M ∧ |Moment.weight L t x| ≤ M := by
  have hK := (isCompact_Icc (a := 0) (b := S.T₀)).prod (isCompact_Icc (a := 0) (b := L))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (S.jet_cont 2).continuousOn
  have hw : Continuous (fun p : ℝ × ℝ => Moment.weight L p.1 p.2) := by unfold Moment.weight; fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro t ht x hx
  exact ⟨(hA (t,x) ⟨ht,hx⟩).trans ((le_max_left ..).trans (le_max_right ..)),
    (hB (t,x) ⟨ht,hx⟩).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem boundary_pair_nonneg {L : ℝ} (S : ModeSetup L) {t : ℝ} (ht : t ∈ Icc 0 S.T₀)
    (z₀ v₀ zL vL : ℝ) :
    0 ≤ Moment.boundary L t L zL vL (S.jet 2 t L) - Moment.boundary L t 0 z₀ v₀ (S.jet 2 t 0) := by
  simpa only [Moment.boundary,jet,div_eq_mul_inv,one_mul] using S.boundary_nonneg ht z₀ v₀ zL vL

end KdV.ModeSetup
