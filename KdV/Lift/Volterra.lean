module
public import KdV.Lift.Profiles
public import KdV.Lift.CauchySystems
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace KdV.Lift

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise application of an operator profile. Both operator and vector
profiles carry the sup norm. -/
noncomputable def mulProfile {L : ℝ} (A : Profile L (E →L[ℝ] E)) :
    Profile L E →L[ℝ] Profile L E := by
  let B : Profile L E →ₗ[ℝ] Profile L E := {
    toFun := fun f => ⟨fun x => A x (f x), A.continuous.clm_apply f.continuous⟩
    map_add' := by intro f g; ext x; exact map_add (A x) _ _
    map_smul' := by intro s f; ext x; exact map_smul (A x) _ _ }
  refine B.mkContinuous ‖A‖ ?_
  intro f
  apply (ContinuousMap.norm_le (B f) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mpr
  intro x
  exact ((A x).le_opNorm (f x)).trans <| mul_le_mul (A.norm_coe_le_norm x) (f.norm_coe_le_norm x)
    (norm_nonneg _) (norm_nonneg _)

noncomputable def multiplicationCLM {L : ℝ} :
    Profile L (E →L[ℝ] E) →L[ℝ] (Profile L E →L[ℝ] Profile L E) := by
  let M : Profile L (E →L[ℝ] E) →ₗ[ℝ] (Profile L E →L[ℝ] Profile L E) := {
    toFun := mulProfile
    map_add' := by intro A B; ext f x; rfl
    map_smul' := by intro s A; ext f x; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Profile L (E →L[ℝ] E)) (F := Profile L E →L[ℝ] Profile L E) M 1 ?_
  intro A
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound (M A) (norm_nonneg A)
  intro f
  apply (ContinuousMap.norm_le ((M A) f) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mpr
  intro x
  exact ((A x).le_opNorm (f x)).trans <| mul_le_mul (A.norm_coe_le_norm x) (f.norm_coe_le_norm x)
    (norm_nonneg _) (norm_nonneg _)

noncomputable def volterra {L : ℝ} (hL : 0 ≤ L) (A : Profile L (E →L[ℝ] E)) :
    Profile L E →L[ℝ] Profile L E :=
  .id ℝ _ - (primitiveCLM hL).comp (mulProfile A)

private theorem kernel_zero {L : ℝ} (hL : 0 ≤ L) (A : Profile L (E →L[ℝ] E))
    (f : Profile L E) (hf : volterra hL A f = 0) : f = 0 := by
  let Af := mulProfile A f
  let r := fun x : ℝ => ∫ s in 0..x, extendProfile hL Af s
  have hc := extendProfile_continuous hL Af
  have hr (x : ℝ) : HasDerivAt r (extendProfile hL Af x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq (x : Icc 0 L) : f x = r x := by
    have h := congrArg (fun (v : Profile L E) => v x) hf
    change f x - r x = 0 at h
    exact sub_eq_zero.mp h
  let V := fun t (q : E) => extendProfile hL A t q
  have hv (x) (hx : x ∈ Icc 0 L) : HasDerivAt r (V x (r x)) x := by
    convert hr x using 1
    dsimp [V,extendProfile]
    rw [projIcc_of_mem hL hx, ← heq ⟨x,hx⟩]
    rfl
  have hu : EqOn r (fun _ => (0:E)) (Icc 0 L) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := V) (s := fun _ => univ)
      (K := ‖A‖₊) ?_ (fun x hx => (hr x).continuousAt.continuousWithinAt)
      (fun x hx => (hv x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const ?_ (fun _ _ => mem_univ _) ?_
    · intro x _
      apply LipschitzWith.lipschitzOnWith
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro p q
      exact ((extendProfile hL A x).lipschitzWith.dist_le_mul p q).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) dist_nonneg)
    · intro x _
      change HasDerivWithinAt _ (extendProfile hL A x 0) _ _
      rw [map_zero]
      exact (hasDerivAt_const x (0:E)).hasDerivWithinAt
    · simp [r]
  ext x
  exact (heq x).trans (hu x.2)

private theorem onto {L : ℝ} (hL : 0 ≤ L) (A : Profile L (E →L[ℝ] E)) (g : Profile L E) :
    ∃ f, volterra hL A f = g := by
  let Ae := extendProfile hL A
  let ge := extendProfile hL g
  have hA := extendProfile_continuous hL A
  have hg := extendProfile_continuous hL g
  obtain ⟨u,hu,du⟩ := affine_segment hL Ae (fun x => Ae x (ge x)) hA.continuousOn
    (hA.clm_apply hg).continuousOn 0 0 (Or.inl rfl)
  have huc : ContinuousOn u (Icc 0 L) := fun x hx => (du x hx).continuousWithinAt
  let U : Profile L E := ⟨_,continuousOn_iff_continuous_domRestrict.mp huc⟩
  let f := U + g
  let Af := mulProfile A f
  have hd (x) (hx : x ∈ Icc 0 L) : HasDerivWithinAt u (extendProfile hL Af x) (Icc 0 L) x := by
    convert du x hx using 1
    dsimp [Ae,ge,extendProfile]
    rw [projIcc_of_mem hL hx]
    exact map_add (A ⟨x,hx⟩) _ _
  refine ⟨f,?_⟩
  ext x
  have hprim : (∫ s in 0..(x:ℝ), extendProfile hL Af s) = u x - u 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.2.1
      (huc.mono (Icc_subset_Icc_right x.2.2)) ?_ ((extendProfile_continuous hL Af).intervalIntegrable _ _)
    intro s hs
    have hsi : s ∈ Ioo 0 L := ⟨hs.1,hs.2.trans_le x.2.2⟩
    exact (hd s (Ioo_subset_Icc_self hsi)).hasDerivAt (Icc_mem_nhds hsi.1 hsi.2)
  change (u x + g x) - (∫ s in 0..(x:ℝ), extendProfile hL Af s) = g x
  rw [hprim,hu,sub_zero]
  abel

/-- No spatial smallness assumption: the Volterra operator is invertible at
every continuous operator profile on the fixed compact interval. -/
theorem volterra_invertible {L : ℝ} (hL : 0 ≤ L) (A : Profile L (E →L[ℝ] E)) :
    (volterra hL A).IsInvertible := by
  let D := volterra hL A
  have hker : D.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (kernel_zero hL A)
  have hrange : D.range = ⊤ := LinearMap.range_eq_top.mpr (onto hL A)
  exact ⟨ContinuousLinearEquiv.ofBijective D hker hrange, rfl⟩

/-- The integral solution for a smoothly parameterized linear ODE is smooth
in the parameter with values in the sup-norm Banach space of profiles. -/
theorem parametrized_volterra {L : ℝ} (hL : 0 ≤ L) {n : WithTop ℕ∞}
    (A : ℝ → Profile L (E →L[ℝ] E)) (g : ℝ → Profile L E)
    (hA : ContDiff ℝ n A) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t => (volterra hL (A t)).inverse (g t)) := by
  let M := multiplicationCLM (L := L) (E := E)
  have hMC : ContDiff ℝ n (fun f => M f) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Profile L (E →L[ℝ] E))
      (F := Profile L E →L[ℝ] Profile L E) M
  have hM : ContDiff ℝ n (fun t => M (A t)) := hMC.comp hA
  have hD : ContDiff ℝ n (fun t => volterra hL (A t)) := by
    change ContDiff ℝ n (fun t => ContinuousLinearMap.id ℝ (Profile L E) -
      (primitiveCLM hL).comp (M (A t)))
    fun_prop
  rw [contDiff_iff_contDiffAt]
  intro t
  have hi := (volterra_invertible hL (A t)).contDiffAt_map_inverse (n := n)
  exact (hi.comp t (hD.contDiffAt)).clm_apply hg.contDiffAt

end KdV.Lift
