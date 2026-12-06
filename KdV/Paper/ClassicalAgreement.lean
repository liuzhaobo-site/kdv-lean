module
public import KdV.Paper.ClassicalReduction
public import KdV.Control.ClassicalWeak

@[expose] public section
namespace KdV
open Set MeasureTheory

/-- Pure classical PDE existence for compatible compactly supported data.
The radius R concerns only the energy norms of the data. -/
def ClassicalExistenceAt (L R T : ℝ) : Prop :=
  ∀ (ψ : SmoothInput L) (g : SmoothInput T),
    ‖testState ψ‖ + ‖testState g‖ < R →
    ∃ Y : Lift.ClassicalSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x

def SmoothClassicalExistence (L R : ℝ) : Prop :=
  ∀ T ∈ Ioc (0:ℝ) 1, ClassicalExistenceAt L R T

theorem smooth_agreement_of_field {L T : ℝ} (hL : 0 < L) (ht : T ∈ Ioc (0:ℝ) 1)
    (F : SmallEnergyFlow L) (ψ : SmoothInput L) (g : SmoothInput T)
    (hs : ‖testState ψ‖ + ‖testState g‖ < F.radius) (Y : Lift.ClassicalSource L T)
    (hb : ∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t)
    (hi : ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x) : SmoothTrajectory F ψ g := by
  refine ⟨Y,hb,hi,?_⟩
  have hini : ⇑(testState ψ) =ᵐ[intervalMeasure L] Y.y 0 := by
    filter_upwards [(smooth_memLp ψ).coeFn_toLp, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with x hx hm
    exact hx.trans (hi x (Ioo_subset_Icc_self hm)).symm
  have hctl : ⇑(testState g) =ᵐ[intervalMeasure T] fun t => Y.y₁ t L := by
    filter_upwards [(smooth_memLp g).coeFn_toLp, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with t hu hm
    exact hu.trans (hb t (Ioo_subset_Icc_self hm)).2.symm
  have hy := classical_energy_solution hL ht.1 Y (fun t hm => (hb t hm).1) _ _ hini hctl
  have eq := F.unique T ht _ _ hs _ hy
  intro t hm
  rw [← eq hm]
  exact (fieldState_ae _ _ Y.contY t).symm

theorem smooth_agreement_at_time {L T : ℝ} (hL : 0 < L) (ht : T ∈ Ioc (0:ℝ) 1)
    (F : SmallEnergyFlow L) (H : ClassicalExistenceAt L F.radius T) : SmoothAtTime F T := by
  intro ψ g hs
  obtain ⟨Y,hb,hi⟩ := H ψ g hs
  exact smooth_agreement_of_field hL ht F ψ g hs Y hb hi

theorem smooth_persistence_of_classical_existence {L : ℝ} (hL : 0 < L)
    (F : SmallEnergyFlow L) (H : SmoothClassicalExistence L F.radius) : SmoothPersistence F :=
  fun T ht => smooth_agreement_at_time hL ht F (H T ht)

def SmallEnergyFlow.restrictRadius {L : ℝ} (F : SmallEnergyFlow L) (r : ℝ)
    (hr : 0 < r) (h : r ≤ F.radius) : SmallEnergyFlow L where
  radius := r
  radius_pos := hr
  K := F.K
  K_nonneg := F.K_nonneg
  solve := F.solve
  solves T ht x u hs := F.solves T ht x u (hs.trans_le h)
  unique T ht x u hs := F.unique T ht x u (hs.trans_le h)
  bounded T ht x u hs := F.bounded T ht x u (hs.trans_le h)
  continuous_terminal T ht x := (F.continuous_terminal T ht x).mono fun _ hs => hs.trans_le h

/-- Assembly with independently stated classical existence and energy
well-posedness, permitting different data radii in the two results. -/
theorem main_of_energy_and_classical_existence
    (energy : ∀ L, Critical L → Nonempty (SmallEnergyFlow L))
    (smooth : ∀ L, Critical L → ∃ r > 0, SmoothClassicalExistence L r) : Theorem11 := by
  apply main_of_pde_inputs
  intro L hc
  obtain ⟨F⟩ := energy L hc
  obtain ⟨r,hr,hR⟩ := smooth L hc
  let G := F.restrictRadius (min F.radius r) (lt_min F.radius_pos hr) (min_le_left _ _)
  have hL : 0 < L := by
    obtain ⟨k,l,hk,_,_,rfl⟩ := hc
    exact Spectrum.length_pos hk
  refine ⟨G,smooth_persistence_of_classical_existence hL G ?_⟩
  intro T ht ψ g hs
  exact hR T ht ψ g (hs.trans_le (min_le_right _ _))

end KdV
