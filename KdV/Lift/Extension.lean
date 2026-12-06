module
public import KdV.Lift.Profiles
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace KdV.Lift

open Set

/-- Extend a scalar profile by its tangent lines outside the closed
segment. This preserves ordinary first derivatives at the two endpoints. -/
noncomputable def tangentExtend {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  let c : ℝ := projIcc 0 L hL s
  f c + g c*(s-c)

theorem tangentExtend_eq {L x : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ) (hx : x ∈ Icc 0 L) :
    tangentExtend hL f g x = f x := by simp [tangentExtend,projIcc_of_mem hL hx]

theorem tangentExtend_derivative {L x : ℝ} (hL : 0 < L) (f g : ℝ → ℝ)
    (hx : x ∈ Icc 0 L) (hd : HasDerivWithinAt f (g x) (Icc 0 L) x) :
    HasDerivAt (tangentExtend hL.le f g) (g x) x := by
  let F := tangentExtend hL.le f g
  have hi : HasDerivWithinAt F (g x) (Icc 0 L) x :=
    hd.congr_of_mem (fun s hs => tangentExtend_eq hL.le f g hs) hx
  have line (e : ℝ) : HasDerivAt (fun s : ℝ => f e + g e*(s-e)) (g e) e := by
    simpa [id] using (((hasDerivAt_id e).sub_const e).const_mul (g e)).const_add (f e)
  have hleft : HasDerivWithinAt F (g x) (Iic 0) x := by
    by_cases h : x ∈ Iic (0:ℝ)
    · obtain rfl : x = 0 := le_antisymm h hx.1
      apply (line 0).hasDerivWithinAt.congr_of_mem _ h
      intro s hs
      simp [F,tangentExtend,(projIcc_eq_left hL).mpr hs]
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Iic.closure_eq]
  have hright : HasDerivWithinAt F (g x) (Ici L) x := by
    by_cases h : x ∈ Ici L
    · have he : x = L := le_antisymm hx.2 h
      subst x
      apply (line L).hasDerivWithinAt.congr_of_mem _ h
      intro s hs
      simp [F,tangentExtend,(projIcc_eq_right hL).mpr hs]
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Ici.closure_eq]
  apply hasDerivWithinAt_univ.mp
  have h := (hleft.hasFDerivWithinAt.union hi.hasFDerivWithinAt).union hright.hasFDerivWithinAt
  rwa [Iic_union_Icc_eq_Iic hL.le,Iic_union_Ici] at h

theorem tangentExtend_joint {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun p : ℝ × ℝ => tangentExtend hL (f p.1) (g p.1) p.2) := by
  let c : ℝ → ℝ := fun s => projIcc 0 L hL s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hsub : Continuous (fun p : ℝ × ℝ => (p.1,c p.2)) := continuous_fst.prodMk (hc.comp continuous_snd)
  exact (hf.comp hsub).add <| (hg.comp hsub).mul <| continuous_snd.sub (hc.comp continuous_snd)

end KdV.Lift
