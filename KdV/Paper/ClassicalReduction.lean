module

public import KdV.Paper.Reduction
public import KdV.Lift.ClassicalLift
@[expose] public section

open Set MeasureTheory
namespace KdV

/-- The high-regularity PDE input. For compactly supported smooth initial
and boundary data, the energy trajectory has a classical representative on
the same cylinder. No Lax lift or energy obstruction appears in the input. -/
def SmoothTrajectory {L T : ℝ} (F : SmallEnergyFlow L) (ψ : SmoothInput L)
    (g : SmoothInput T) : Prop :=
  ∃ Y : Lift.ClassicalSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      (∀ x ∈ Icc 0 L, Y.y 0 x = ψ x) ∧
      ∀ t ∈ Icc 0 T, Y.y t =ᵐ[intervalMeasure L] F.solve T (testState ψ) (testState g) t

def SmoothAtTime {L : ℝ} (F : SmallEnergyFlow L) (T : ℝ) : Prop :=
  ∀ (ψ : SmoothInput L) (g : SmoothInput T), ‖testState ψ‖ + ‖testState g‖ < F.radius → SmoothTrajectory F ψ g

def SmoothPersistence {L : ℝ} (F : SmallEnergyFlow L) : Prop :=
  ∀ T ∈ Ioc (0:ℝ) 1, SmoothAtTime F T

theorem smooth_realization_on_ray {L : ℝ} (hL : 0 < L) (F : SmallEnergyFlow L)
    (S : ModeSetup L) (H : ∀ T ∈ Ioc (0:ℝ) S.T₀, ∀ ρ : ℝ, 0 < ρ → ∀ g : SmoothInput T,
      ‖testState (ρ • S.direction)‖+‖testState g‖ < F.radius → SmoothTrajectory F (ρ • S.direction) g) :
    SmoothRealization F S := by
  intro T hT ρ hρ u hu hs
  obtain ⟨g,hg⟩ := hu
  have hgu : testState g = u := Lp.ext ((smooth_memLp g).coeFn_toLp.trans hg.symm)
  have hψ : testState (ρ • S.direction) = ρ • testState S.direction := by
    apply Lp.ext
    exact (smooth_memLp (ρ • S.direction)).coeFn_toLp.trans
      (((smooth_memLp S.direction).coeFn_toLp.symm.const_smul ρ).trans (Lp.coeFn_smul ..).symm)
  obtain ⟨Y,hbd,hinit,hrep⟩ := H T hT ρ hρ g
    (by simpa [hψ,hgu] using hs)
  obtain ⟨Z,hev,hsp,h₀,h₁⟩ := Lift.classical_lift_exists hL hT.1.le Y
  refine ⟨Z,Y.y,⟨?_,hev,hsp,?_,?_,⟨h₀,h₁⟩⟩,?_⟩
  · intro t _
    exact Y.contY.comp (continuous_const.prodMk continuous_id)
  · exact fun t ht => ⟨Y.left t ht, (hbd t ht).1⟩
  · intro x hx
    exact hinit x ((uIcc_of_le hL.le) ▸ hx)
  · simpa [hψ,hgu] using hrep

theorem smooth_realization_on_mode_interval {L : ℝ} (hL : 0 < L) (F : SmallEnergyFlow L)
    (S : ModeSetup L) (H : ∀ T ∈ Ioc (0:ℝ) S.T₀, SmoothAtTime F T) : SmoothRealization F S :=
  smooth_realization_on_ray hL F S (fun T ht ρ _ => H T ht (ρ • S.direction))

theorem smooth_realization_of_persistence {L : ℝ} (hL : 0 < L) (F : SmallEnergyFlow L)
    (H : SmoothPersistence F) (S : ModeSetup L) : SmoothRealization F S :=
  smooth_realization_on_mode_interval hL F S (fun T ht => H T ⟨ht.1,ht.2.trans S.time_le_one⟩)

/-- Full v35 obstruction, relative only to the two explicit PDE inputs. -/
theorem main_of_pde_inputs
    (H : ∀ L, Critical L → ∃ F : SmallEnergyFlow L, SmoothPersistence F) : Theorem11 := by
  apply main_of_analytic_inputs
  intro L hc
  obtain ⟨F,hF⟩ := H L hc
  obtain ⟨k,l,hk,_,_,rfl⟩ := hc
  exact ⟨F,smooth_realization_of_persistence (Spectrum.length_pos hk) F hF⟩

end KdV
