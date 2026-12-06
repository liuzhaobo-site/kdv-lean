module
public import KdV.Paper.VerifiedLinear
@[expose] public section
open Set
namespace KdV

/-- Only the physical short interval in the statement needs smooth persistence. -/
def ShortCylinderInput : Prop :=
  ∀ L, Critical L → ∃ r > 0, ∀ T ∈ Ioc (0:ℝ) (1/4), ∀ (ψ : SmoothInput L) (g : SmoothInput T),
    ‖testState ψ‖ + ‖testState g‖ < r → ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧ ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x

def ModeSetup.limitTime {L : ℝ} (S : ModeSetup L) (a : ℝ) (ha : 0 < a) : ModeSetup L :=
  { S with
    T₀ := min S.T₀ a
    time_pos := lt_min S.time_pos ha
    time_le_one := (min_le_left _ _).trans S.time_le_one
    left_positive := fun t ht => S.left_positive t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    right_positive := fun t ht => S.right_positive t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ }

theorem paper_of_short_cylinder (H : ShortCylinderInput) : Theorem11 ∧ FractionalCorollary := by
  suffices h : Theorem11 from ⟨h,corollary_of_theorem11 h⟩
  intro L hc
  have hL := critical_length_pos hc
  obtain ⟨linear⟩ := linear_pde_input L hc
  obtain ⟨r,hr,h⟩ := H L hc
  let F := linear.toSmallEnergyFlow
  let G := F.restrictRadius (min F.radius r) (lt_min F.radius_pos hr) (min_le_left _ _)
  obtain ⟨S⟩ := modeSetup_of_critical hc
  let S' := S.limitTime (1/4) (by norm_num)
  apply obstruction_of_flow_and_lift hL G S'
  apply smooth_realization_on_mode_interval hL G S'
  intro T ht
  have ht' : T ∈ Ioc (0:ℝ) (1/4) := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
  apply smooth_agreement_at_time hL ⟨ht.1,ht.2.trans S'.time_le_one⟩ G
  intro ψ g hs
  obtain ⟨Y,bd,hi⟩ := h T ht' ψ g (hs.trans_le (min_le_right ..))
  refine ⟨Y.extend hL ht.1,?_,?_⟩
  · intro t hm
    change Lift.rectExtend L T Y.y t L = 0 ∧ Lift.rectExtend L T Y.y₁ t L = g t
    simpa only [Lift.rectExtend_eq hL ht.1 _ hm (right_mem_Icc.mpr hL.le)] using bd t hm
  · intro x hx
    change Lift.rectExtend L T Y.y 0 x = ψ x
    rw [Lift.rectExtend_eq hL ht.1 _ (left_mem_Icc.mpr ht.1.le) hx,hi x hx]

end KdV
