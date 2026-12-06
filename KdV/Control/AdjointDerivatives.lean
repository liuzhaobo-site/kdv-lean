module
public import KdV.Control.WeakEquation
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace KdV
open Set

theorem adjoint_spatial_slice {L T : ℝ} {φ : SpaceTimeField} (hφ : AdjointTest L T φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ 3 (fun x => φ (t,x)) (Icc 0 L) :=
  hφ.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs => ⟨ht,hs⟩)

theorem adjoint_spatial_jet {L T : ℝ} (hL : 0 < L) {φ : SpaceTimeField}
    (hφ : AdjointTest L T φ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (hn : n < 3) :
    ∀ x ∈ Icc 0 L, HasDerivWithinAt (dxField L n φ t) (dxField L (n+1) φ t x) (Icc 0 L) x := by
  have h := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hL)).mp
    (adjoint_spatial_slice hφ ht)
  intro x hx
  unfold dxField
  rw [iteratedDerivWithin_succ]
  exact (h.2 n hn x hx).hasDerivWithinAt

theorem adjoint_spatial_cont {L T : ℝ} (hL : 0 < L) {φ : SpaceTimeField}
    (hφ : AdjointTest L T φ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (hn : n ≤ 3) :
    ContinuousOn (dxField L n φ t) (Icc 0 L) :=
  ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hL)).mp
    (adjoint_spatial_slice hφ ht)).1 n hn

theorem adjoint_time_jet {L T : ℝ} {φ : SpaceTimeField} (hφ : AdjointTest L T φ)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun s => φ (s,x)) (dtField T φ t x) (Icc 0 T) t := by
  have h : ContDiffOn ℝ 3 (fun s => φ (s,x)) (Icc 0 T) :=
    hφ.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs,hx⟩)
  exact (h.differentiableOn (by norm_num) t ht).hasDerivWithinAt

theorem adjoint_first_partials {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    ContinuousOn (fun p : ℝ × ℝ => dtField T φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 L) ∧
    ContinuousOn (fun p : ℝ × ℝ => dxField L 1 φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 L) := by
  let S := Icc 0 T ×ˢ Icc 0 L
  have hF : ContinuousOn (fderivWithin ℝ φ S) S := hφ.1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hL)) (by norm_num)
  constructor
  · apply (hF.clm_apply (continuousOn_const (c := ((1,0):ℝ×ℝ)))).congr
    intro p hp
    have hd := (hφ.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun s : ℝ => (s,p.2)) (1,0) (Icc 0 T) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hm : MapsTo (fun s : ℝ => (s,p.2)) (Icc 0 T) S := fun _ hs => ⟨hs,hp.2⟩
    exact (hd.comp_hasDerivWithinAt p.1 hpath hm).derivWithin
      (uniqueDiffOn_Icc hT _ hp.1)
  · apply (hF.clm_apply (continuousOn_const (c := ((0,1):ℝ×ℝ)))).congr
    intro p hp
    have hd := (hφ.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun s : ℝ => (p.1,s)) (0,1) (Icc 0 L) p.2 :=
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
    have hm : MapsTo (fun s : ℝ => (p.1,s)) (Icc 0 L) S := fun _ hs => ⟨hp.1,hs⟩
    change iteratedDerivWithin 1 (fun s => φ (p.1,s)) (Icc 0 L) p.2 =
      fderivWithin ℝ φ S p (0,1)
    rw [iteratedDerivWithin_one]
    convert (hd.comp_hasDerivWithinAt p.2 hpath hm).derivWithin
      (uniqueDiffOn_Icc hL _ hp.2) using 1
    all_goals rfl

end KdV
