module
public import KdV.Paper.RealRestriction
public import KdV.Paper.NguyenEndpoints
public import KdV.Operator.PrincipalGraph
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KdV

/-- The L² obstruction and all real H^s obstructions use the very same
T₀, η, amplitude bound, quantitative loss and compactly supported direction.
Solutions are tested in the unrestricted Nguyen formulation; graph norms,
endpoint domains and real-only extension costs here are concrete. -/
theorem paper_common_radius {L : ℝ} (hc : Critical L) :
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
    ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧
      (∀ T ∈ Ioc (0:ℝ) T₀, ∀ ρ ∈ Ioo (0:ℝ) r, ∀ u : IntervalL2 T, ‖u‖ < η →
        (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
        ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖) ∧
      ∀ s : ℝ, ∀ hs : 0 ≤ s, ∃ p : kdVRealPrincipalGraph hc s hs,
        kdVPrincipalInclusion hc s hs p = testState ψ ∧
        Tendsto (fun ρ : ℝ => ρ • p) (𝓝 0) (𝓝 0) ∧
        ∀ T ∈ Ioc (0:ℝ) T₀, ∀ ρ ∈ Ioo (0:ℝ) r, ∀ u : IntervalL2 T,
          (realExtensionNorms s u).Nonempty → sInf (realExtensionNorms s u) < η →
          (∃ y, NguyenSolution (kdVPrincipalInclusion hc s hs (ρ • p),u) y) ∧
          (∀ y, NguyenSolution (kdVPrincipalInclusion hc s hs (ρ • p),u) y → c*ρ ≤ ‖y T‖) ∧
          ¬ ∃ y, NguyenSolution (kdVPrincipalInclusion hc s hs (ρ • p),u) y ∧ y T = 0 := by
  obtain ⟨T₀,η,r,c,hT₀,hη,hr,hc',ψ,hψ,H⟩ := paper_obstruction_nguyen L hc
  refine ⟨T₀,η,r,c,hT₀,hη,hr,hc',ψ,hψ,fun T hT ρ hρ => H T hT.1 hT.2 ρ hρ.1 hρ.2,?_⟩
  intro s hs
  obtain ⟨p,hp⟩ := kdVPrincipal_test hc hs ψ
  refine ⟨p,hp,?_,?_⟩
  · have e : Tendsto (fun ρ : ℝ => ρ • p) (𝓝 0) (𝓝 ((0:ℝ) • p)) :=
      (continuous_id.smul continuous_const : Continuous (fun ρ : ℝ => ρ • p)).tendsto 0
    rwa [zero_smul] at e
  · intro T hT ρ hρ u ext small
    have e := (extensionNorms_real_nonempty_iff u).mp ext
    have hu := (norm_le_restrictionNorm hs u e).trans_lt (by rwa [restrictionNorm_eq_real hs u e])
    obtain ⟨hy,bound⟩ := H T hT.1 hT.2 ρ hρ.1 hρ.2 u hu
    rw [map_smul,hp]
    refine ⟨hy,bound,?_⟩
    rintro ⟨y,dy,hzero⟩
    have hb := bound y dy
    rw [hzero,norm_zero] at hb
    exact (not_lt_of_ge hb) (mul_pos hc' hρ.1)

end KdV
