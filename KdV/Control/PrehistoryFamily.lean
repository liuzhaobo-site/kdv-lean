module
public import KdV.Control.PrehistoryJets
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace KdV

def testFamily {L : ℝ} (F : ℝ → SmoothInput L) (p : ℝ × ℝ) := F p.1 p.2

theorem testFamily_derivative {L : ℝ} (F : ℝ → SmoothInput L) (hf : ContDiff ℝ ∞ (testFamily F)) :
    ContDiff ℝ ∞ (testFamily (fun r => testDerivative (F r))) := by
  have hs : ContDiff ℝ ∞ (fun p => fderiv ℝ (testFamily F) p ((0,1) : ℝ×ℝ)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  convert hs using 1
  funext p
  have hd : HasDerivAt (fun x : ℝ => (p.1,x)) ((0,1) : ℝ×ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h := (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd
  exact h.deriv

theorem testFamily_kdv {L : ℝ} (F : ℝ → SmoothInput L) (hf : ContDiff ℝ ∞ (testFamily F)) :
    ContDiff ℝ ∞ (testFamily (fun r => testKdV (F r))) :=
  (testFamily_derivative F hf).add
    (testFamily_derivative _ (testFamily_derivative _ (testFamily_derivative F hf)))

/-- Smoothness in both the amplitude and position for every compatibility jet. -/
theorem initialJet_family_smooth {L : ℝ} (ψ : SmoothInput L) (n : ℕ) :
    ContDiff ℝ ∞ (testFamily (fun r => initialJet (r • ψ) n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have he : testFamily (fun r => initialJet (r • ψ) 0) =
          fun p : ℝ×ℝ => p.1*ψ p.2 := by funext p; rw [testFamily,initialJet]; rfl
      rw [he]; exact contDiff_fst.mul (ψ.contDiff.comp contDiff_snd)
    | succ n =>
      have hn := ih n (Nat.lt_succ_self n)
      let W := fun j => testFamily (fun r => initialJet (r • ψ) j)
      let X := fun j => testFamily (fun r => testDerivative (initialJet (r • ψ) j))
      let A := testFamily (fun r => testKdV (initialJet (r • ψ) n))
      have he : testFamily (fun r => initialJet (r • ψ) (n+1)) = fun p =>
        -A p - ∑ j : Fin (n+1), (n.choose j : ℝ)*W j p*X (n-j) p := by
        funext p
        exact eq_sub_of_add_eq (by
          dsimp [W,X,A,testFamily]
          linarith [initialJet_recurrence (p.1 • ψ) n p.2])
      rw [he]
      apply (testFamily_kdv _ hn).neg.sub
      apply ContDiff.sum
      intro j _
      exact (contDiff_const.mul (ih j j.isLt)).mul
        (testFamily_derivative _ (ih (n-j) (Nat.lt_succ_of_le (Nat.sub_le ..))))

theorem initialJet_zero_input {L : ℝ} (n : ℕ) : initialJet (0 : SmoothInput L) n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [initialJet]
    | succ n =>
      ext x
      have h0 := initialJet_recurrence (0 : SmoothInput L) n x
      have sum0 : (∑ j : Fin (n+1), (n.choose j : ℝ)*initialJet (0 : SmoothInput L) j x *
          testDerivative (initialJet (0 : SmoothInput L) (n-j)) x) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [ih j j.isLt]; simp)
      rw [ih n (Nat.lt_succ_self _),sum0] at h0
      simpa [testKdV_apply] using h0

/-- A fixed smooth cutoff for preparation before the joining time. -/
def prepCut (s : ℝ) := Real.smoothTransition (16*s+2) * Real.smoothTransition (2-16*s)

theorem prepCut_smooth : ContDiff ℝ ∞ prepCut := by
  apply (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)).mul
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem prepCut_plateau {s : ℝ} (hs : |s| ≤ 1/16) : prepCut s = 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hs
  simp only [prepCut,Real.smoothTransition.one_of_one_le (show 1 ≤ 16*s+2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2-16*s by linarith),mul_one]

theorem prepCut_off {s : ℝ} (hs : 1/8 ≤ |s|) : prepCut s = 0 := by
  rcases le_abs.mp hs with h | h
  · rw [prepCut,Real.smoothTransition.zero_of_nonpos (show 2-16*s ≤ 0 by linarith),mul_zero]
  · rw [prepCut,Real.smoothTransition.zero_of_nonpos (show 16*s+2 ≤ 0 by linarith),zero_mul]

end KdV
