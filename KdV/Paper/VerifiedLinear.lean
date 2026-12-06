module
public import KdV.Paper.Verification
public import KdV.Paper.UniformGenerators
public import KdV.Control.ConcreteGenerators
public import KdV.Control.OrbitClassical
public import KdV.Control.SourceCausality
@[expose] public section
namespace KdV

theorem classical_neumann_generators {L T : ℝ} (hc : Critical L) (hT : 0 < T) :
    ClassicalNeumannGenerators (critical_length_pos hc).le hT.le := by
  obtain ⟨R⟩ := shifts_exist hc
  apply classical_generators_of_orbits hc (critical_length_pos hc) hT R
  intro q q' U D
  exact U.classicalField_exists (critical_length_pos hc) hT R D.field D.cont D.represents D.time D.contRate

/-- Uniform rough Neumann well-posedness for every critical length, constructed
from the spatial graph, the classical elementary solutions, and density. -/
theorem linear_pde_input : LinearPDEInput := by
  intro L hc
  let hL := critical_length_pos hc
  exact ⟨uniformNeumannOfGenerators hL (fun _ ht => classical_neumann_generators hc ht.1)
    (fun _ ht => forcedWeak_energy_unique hc hL ht.1)
    (fun _ ht F => F.causal_of_critical (hL := hL) (hT := ht.1) hc)⟩

/-- Only nonlinear classical persistence on the finite physical cylinder
remains as a PDE input to both manuscript statements. -/
theorem paper_of_classical_pde (classical : ClassicalPDEInput) : Theorem11 ∧ FractionalCorollary :=
  paper_of_linear_and_classical linear_pde_input classical

end KdV
