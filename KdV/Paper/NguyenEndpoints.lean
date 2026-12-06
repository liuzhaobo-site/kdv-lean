module
public import KdV.Paper.Main
public import KdV.Control.UnrestrictedProduct
public import KdV.Control.NguyenSolution
public import KdV.Control.WeakTraceUniqueness

@[expose] public section
noncomputable section
namespace KdV
open Set

/-- The nonlinear energy solution with all data imposed solely by the integral
test has exactly the same trajectories as the version with explicit traces. -/
theorem nguyen_iff_energy {L T : ℝ} (hc : Critical L) (ht : T ∈ Ioc 0 1)
    {d : NeumannData L T} {y : ℝ → IntervalL2 L} :
    NguyenSolution d y ↔ EnergySolution L T d.1 d.2 y := by
  let hL := critical_length_pos hc
  refine ⟨?_,fun hy => hy.nguyen hL⟩
  rintro ⟨cy,hy,p,hp,hd,hw⟩
  obtain ⟨A⟩ := linear_pde_input L hc
  exact nguyen_recover_traces hL ht.1 d cy hy hp hd hw (-(weakH1Product hL.le hy hp))
    ((weakIdentity_iff_forced_of_h1 hL d hy hp hd).mp hw) (A.response T ht)
    (fun Y _ cv V => forcedWeak_unique_curves hc ht.1 cy cv Y V)

/-- The paper's quantitative obstruction even for the least restrictive
Nguyen test formulation: the initial condition and both spatial Dirichlet
traces are conclusions of the test identity and the natural H¹ regularity. -/
theorem paper_obstruction_nguyen (L : ℝ) (hc : Critical L) :
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
    ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ T, 0 < T → T ≤ T₀ →
    ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
      (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
      ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖ := by
  obtain ⟨T₀,η,r,c,hT₀,hη,hr,hc',ψ,hψ,h⟩ := paper_obstruction L hc
  refine ⟨min 1 T₀,η,r,c,lt_min zero_lt_one hT₀,hη,hr,hc',ψ,hψ,?_⟩
  intro T hT hshort ρ hρ hρ' u hu
  have he (d : NeumannData L T) (y : ℝ → IntervalL2 L) : NguyenSolution d y ↔ EnergySolution L T d.1 d.2 y :=
    nguyen_iff_energy hc ⟨hT,hshort.trans (min_le_left ..)⟩
  obtain ⟨⟨y,hy⟩,bound⟩ := h T hT (hshort.trans (min_le_right ..)) ρ hρ hρ' u hu
  exact ⟨⟨y,(he (ρ • testState ψ,u) y).mpr hy⟩,fun z hz => bound z ((he _ z).mp hz)⟩

end KdV
