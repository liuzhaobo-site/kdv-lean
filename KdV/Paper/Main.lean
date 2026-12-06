module
public import KdV.Paper.MotherClassical
public import KdV.Paper.RayCylinder
public import KdV.Control.PreparationRadius
public import KdV.Control.PreparedForcing

@[expose] public section
noncomputable section
namespace KdV
open Set

/-- Classical persistence on every nonzero smooth initial ray. The radius
depends on the fixed direction, while covering all short times and controls. -/
theorem ray_cylinder_input : RayCylinderInput := by
  intro L hc ψ hψ
  let hL := critical_length_pos hc
  obtain ⟨A⟩ := linear_pde_input L hc
  let F := A.response 1 (by constructor <;> norm_num)
  let Q := preparedPastForce hL.le ψ
  have cQ (ρ : ℝ) : ContDiff ℝ 2 (Q ρ) := preparedPastForce_C2 hL.le ψ ρ
  obtain ⟨R,hR,small⟩ := prepared_mother_radius hL F ψ hψ Q (fun ρ => (cQ ρ).continuous)
    (preparedForces_tendsto_zero hL.le (S := 1) (by norm_num) ψ).2
  refine ⟨R,hR,?_⟩
  intro T ht ρ hρ g hsize
  obtain ⟨hW,hdata⟩ := small T ht ρ hρ g hsize
  have ht1 : T ∈ Ioc 0 1 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  apply prepared_mother_classical hc hL ht.1 ht.2 F (A.response T ht1) ψ g ρ (Q ρ) (cQ ρ)
    (fun _ h => preparedPastForce_early hL.le ψ ρ h)
    (fun _ h => preparedPastForce_late hL.le ψ ρ (le_add_of_nonneg_right h.1)) hdata
  exact prepared_mother_prefix hc hL F ψ ρ g (Q ρ) (cQ ρ).continuous
    (preparedFullForcing hL.le (by norm_num) ψ ρ) (preparedFullForcing_ae hL.le (by norm_num) ψ ρ)
    (fun _ h => preparedPastForce_ae_of_le hL.le ψ ρ h.2.le) hW hdata.le

/-- Theorem 1.1, with explicit existence and a terminal bound for every
energy solution of the original right Neumann KdV equation. -/
theorem paper_obstruction : Theorem11 :=
  (paper_of_ray_cylinder ray_cylinder_input).1

/-- Corollary 1.2 on the real slices of the positive-axis power graphs. -/
theorem paper_fractional_corollary : FractionalCorollary :=
  corollary_of_theorem11 paper_obstruction

end KdV
