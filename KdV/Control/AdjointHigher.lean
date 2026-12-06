module
public import KdV.Control.AdjointDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace KdV
open Set
open scoped ContDiff

theorem spatial_partial_contDiffOn {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {n m : ℕ} {φ : SpaceTimeField} (hφ : ContDiffOn ℝ n φ (Icc 0 T ×ˢ Icc 0 L))
    (hm : m+1 ≤ n) :
    ContDiffOn ℝ m (fun p : ℝ×ℝ => derivWithin (fun s => φ (p.1,s)) (Icc 0 L) p.2)
      (Icc 0 T ×ˢ Icc 0 L) := by
  let S := Icc 0 T ×ˢ Icc 0 L
  have hns : (m : ℕ∞ω)+1 ≤ n := by exact_mod_cast hm
  have hn : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) hm
  have hD := hφ.fderivWithin ((uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hL)) hns
  apply (hD.clm_apply (contDiffOn_const (c := ((0,1):ℝ×ℝ)))).congr
  intro p hp
  have hd := (hφ.differentiableOn (zero_lt_one.trans_le hn).ne' p hp).hasFDerivWithinAt
  have hm' : MapsTo (fun s : ℝ => (p.1,s)) (Icc 0 L) S := fun s hs => ⟨hp.1,hs⟩
  have hp' := ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt (s := Icc 0 L)
  convert (hd.comp_hasDerivWithinAt p.2 hp' hm').derivWithin (uniqueDiffOn_Icc hL _ hp.2) using 1
  all_goals rfl

/-- Repeated spatial derivatives retain joint continuity in both coordinates,
including all four edges, for every C³ rectangular adjoint test. -/
theorem adjoint_third_spatial_cont {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    ContinuousOn (fun p : ℝ×ℝ => dxField L 3 φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 L) := by
  have h₁ := spatial_partial_contDiffOn (n := 3) (m := 2) hL hT hφ.1 (by decide)
  have h₂ := spatial_partial_contDiffOn (n := 2) (m := 1) hL hT h₁ (by decide)
  have h₃ := spatial_partial_contDiffOn (n := 1) (m := 0) hL hT h₂ (by decide)
  apply h₃.continuousOn.congr
  intro p _
  simp only [dxField, iteratedDerivWithin_succ, iteratedDerivWithin_zero]

end KdV
