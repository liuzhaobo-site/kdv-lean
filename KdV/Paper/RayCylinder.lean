module
public import KdV.Paper.ShortCylinder
@[expose] public section
open Set
namespace KdV

/-- A fixed smooth initial direction may determine its own regularity radius.
The control is still arbitrary in the one prescribed open L² ball. -/
def RayCylinderInput : Prop :=
  ∀ L, Critical L → ∀ ψ : SmoothInput L, testState ψ ≠ 0 → ∃ r > 0, ∀ T ∈ Ioc (0:ℝ) (1/4),
    ∀ ρ : ℝ, 0 < ρ → ∀ g : SmoothInput T, ‖testState (ρ • ψ)‖ + ‖testState g‖ < r →
      ∃ Y : Lift.CylinderSource L T, (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
        ∀ x ∈ Icc 0 L, Y.y 0 x = (ρ • ψ) x

theorem paper_of_ray_cylinder (H : RayCylinderInput) : Theorem11 ∧ FractionalCorollary := by
  suffices h : Theorem11 from ⟨h,corollary_of_theorem11 h⟩
  intro L hc
  have hL := critical_length_pos hc
  obtain ⟨linear⟩ := linear_pde_input L hc
  obtain ⟨S⟩ := modeSetup_of_critical hc
  let S' := S.limitTime (1/4) (by norm_num)
  obtain ⟨r,hr,h⟩ := H L hc S'.direction S'.state_ne
  let F := linear.toSmallEnergyFlow
  let G := F.restrictRadius (min F.radius r) (lt_min F.radius_pos hr) (min_le_left _ _)
  apply obstruction_of_flow_and_lift hL G S'
  apply smooth_realization_on_ray hL G S'
  intro T ht ρ hρ g hs
  have ht' : T ∈ Ioc (0:ℝ) (1/4) := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
  obtain ⟨Y,bd,hi⟩ := h T ht' ρ hρ g (hs.trans_le (min_le_right ..))
  apply smooth_agreement_of_field hL ⟨ht.1,ht.2.trans S'.time_le_one⟩ G _ g hs (Y.extend hL ht.1)
  · intro t hm
    change Lift.rectExtend L T Y.y t L = 0 ∧ Lift.rectExtend L T Y.y₁ t L = g t
    simpa only [Lift.rectExtend_eq hL ht.1 _ hm (right_mem_Icc.mpr hL.le)] using bd t hm
  · intro x hx
    change Lift.rectExtend L T Y.y 0 x = (ρ • S'.direction) x
    rw [Lift.rectExtend_eq hL ht.1 _ (left_mem_Icc.mpr ht.1.le) hx,hi x hx]

end KdV
