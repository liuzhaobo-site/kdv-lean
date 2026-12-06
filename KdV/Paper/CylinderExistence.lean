module
public import KdV.Paper.ClassicalAgreement
public import KdV.Lift.CylinderExtension
public import KdV.Paper.NeumannFlow

@[expose] public section
namespace KdV
open Set

/-- The remaining classical PDE existence statement posed entirely on the
physical rectangle. It uses the original data norm and one-sided jets. -/
def SmoothCylinderExistence (L R : ℝ) : Prop :=
  ∀ T ∈ Ioc (0:ℝ) 1, ∀ (ψ : SmoothInput L) (g : SmoothInput T),
    ‖testState ψ‖ + ‖testState g‖ < R →
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x

theorem smoothExistence_iff_cylinder {L R : ℝ} (hL : 0 < L) :
    SmoothClassicalExistence L R ↔ SmoothCylinderExistence L R := by
  constructor
  · intro h T ht ψ g hs
    obtain ⟨Y,hb,hi⟩ := h T ht ψ g hs
    exact ⟨Y.restrict,hb,hi⟩
  · intro h T ht ψ g hs
    obtain ⟨Y,hb,hi⟩ := h T ht ψ g hs
    refine ⟨Y.extend hL ht.1,?_,?_⟩
    · intro t hm
      change Lift.rectExtend L T Y.y t L = 0 ∧ Lift.rectExtend L T Y.y₁ t L = g t
      simpa only [Lift.rectExtend_eq hL ht.1 _ hm (right_mem_Icc.mpr hL.le)] using hb t hm
    · intro x hx
      change Lift.rectExtend L T Y.y 0 x = ψ x
      rw [Lift.rectExtend_eq hL ht.1 _ (left_mem_Icc.mpr ht.1.le) hx,hi x hx]

/-- Assembly requiring uniform linear well-posedness and the finite-order
classical PDE theorem on closed rectangles. The classical input does not
presuppose either a Lax lift or equality to a separately specified flow. -/
theorem main_of_linear_and_cylinder
    (linear : ∀ L, Critical L → ∀ h : 0 ≤ L, Nonempty (UniformLinearNeumann h))
    (smooth : ∀ L, Critical L → ∃ r > 0, SmoothCylinderExistence L r) : Theorem11 := by
  apply main_of_energy_and_classical_existence
  · intro L hc
    have hL : 0 ≤ L := by
      obtain ⟨k,l,hk,_,_,rfl⟩ := hc
      exact (Spectrum.length_pos hk).le
    obtain ⟨F⟩ := linear L hc hL
    exact ⟨F.toSmallEnergyFlow⟩
  · intro L hc
    obtain ⟨r,hr,h⟩ := smooth L hc
    obtain ⟨k,l,hk,_,_,rfl⟩ := hc
    exact ⟨r,hr,(smoothExistence_iff_cylinder (Spectrum.length_pos hk)).mpr h⟩

end KdV
