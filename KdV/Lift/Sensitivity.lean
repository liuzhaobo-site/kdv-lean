module
public import KdV.Lift.Volterra
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace KdV.Lift

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem linear_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) {u : ℝ → E} {ut : E} {t : ℝ} (h : HasDerivAt u ut t) :
    HasDerivAt (fun s => M (u s)) (M ut) t := M.hasFDerivAt.comp_hasDerivAt t h

noncomputable def constantProfile {L : ℝ} : E →L[ℝ] Profile L E := by
  let P : E →ₗ[ℝ] Profile L E := {
    toFun := ContinuousMap.const _
    map_add' := by intro f g; rfl
    map_smul' := by intro c f; rfl }
  refine P.mkContinuous 1 ?_
  intro e
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg e)).mpr fun _ => le_rfl

/-- A parameterized linear system and its variational equation constructed
on the full spatial segment. The sensitivity W is the actual parameter
derivative of U in the uniform norm, including both spatial endpoints. -/
theorem affine_profile_sensitivity {L : ℝ} (hL : 0 ≤ L)
    (A : ℝ → Profile L (E →L[ℝ] E)) (B : ℝ → Profile L E) (p : ℝ → E)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hp : ContDiff ℝ 1 p) :
    ∃ U W : ℝ → Profile L E, ContDiff ℝ 1 U ∧ Continuous W ∧
      (∀ t, HasDerivAt U (W t) t) ∧
      (∀ t, U t = constantProfile (p t) + primitiveCLM hL (mulProfile (A t) (U t) + B t)) ∧
      (∀ t, W t = constantProfile (deriv p t) + primitiveCLM hL
        (mulProfile (deriv A t) (U t) + mulProfile (A t) (W t) + deriv B t)) := by
  let P := primitiveCLM (E := E) hL
  let C := constantProfile (L := L) (E := E)
  let M := multiplicationCLM (L := L) (E := E)
  let g := fun t => C (p t) + P (B t)
  have hg : ContDiff ℝ 1 g := (C.contDiff.comp hp).add (P.contDiff.comp hB)
  let U := fun t => (volterra hL (A t)).inverse (g t)
  have hU : ContDiff ℝ 1 U := parametrized_volterra hL A g hA hg
  let W := deriv U
  have du (t : ℝ) : HasDerivAt U (W t) t := ((contDiff_one_iff_deriv.mp hU).1 t).hasDerivAt
  have heq (t : ℝ) : U t = C (p t) + P (M (A t) (U t) + B t) := by
    have h := (volterra_invertible hL (A t)).self_apply_inverse (g t)
    change U t - P (M (A t) (U t)) = C (p t) + P (B t) at h
    calc
      U t = C (p t) + P (B t) + P (M (A t) (U t)) := sub_eq_iff_eq_add.mp h
      _ = _ := by rw [map_add]; abel
  refine ⟨U,W,hU,(contDiff_one_iff_deriv.mp hU).2,du,heq,?_⟩
  intro t
  have dp := C.hasFDerivAt.comp_hasDerivAt t (((contDiff_one_iff_deriv.mp hp).1 t).hasDerivAt)
  have dA := linear_derivative (E := Profile L (E →L[ℝ] E))
    (F := Profile L E →L[ℝ] Profile L E) M (((contDiff_one_iff_deriv.mp hA).1 t).hasDerivAt)
  have dF := (dA.clm_apply (du t)).add (((contDiff_one_iff_deriv.mp hB).1 t).hasDerivAt)
  have dR := dp.add (P.hasFDerivAt.comp_hasDerivAt t dF)
  apply (du t).unique
  convert dR using 1
  · exact funext heq
  · rfl

end KdV.Lift
