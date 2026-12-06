module
public import KdV.Paper.UniformGenerators
public import KdV.Control.SourceCausality
public import KdV.Paper.ScalarClassical
@[expose] public section
noncomputable section
open Set
namespace KdV

/-- On a critical length, the three pure smooth existence results alone
suffice for every linear response axiom, including rough uniqueness and causality. -/
def criticalUniformNeumannOfGenerators {L : ℝ} (hc : Critical L) (hL : 0 < L)
    (G : ∀ T : ℝ, ∀ hT : T ∈ Ioc 0 1, ClassicalNeumannGenerators hL.le hT.1.le) :
    UniformLinearNeumann hL.le :=
  uniformNeumannOfGenerators hL G (fun _ ht => forcedWeak_energy_unique hc hL ht.1)
    (fun _ ht F => F.causal_of_critical (hL := hL) (hT := ht.1) hc)

/-- The paper's main theorem conditional only on the three classical elementary
linear problems and the finite-order scalar nonlinear regularity/existence theorem. -/
theorem main_of_generators_and_scalar
    (pure : ∀ L, Critical L → ∀ hL : 0 < L, ∀ T : ℝ, ∀ hT : T ∈ Ioc 0 1,
      ClassicalNeumannGenerators hL.le hT.1.le)
    (smooth : ∀ L, Critical L → ∃ r > 0, SmoothScalarExistence L r) : Theorem11 := by
  apply main_of_linear_and_cylinder
  · intro L hc _
    have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
    exact ⟨criticalUniformNeumannOfGenerators hc hL (pure L hc hL)⟩
  · intro L hc
    have hL : 0 < L := by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk
    obtain ⟨r,hr,hs⟩ := smooth L hc
    exact ⟨r,hr,(smoothCylinder_iff_scalar hL).mpr hs⟩

end KdV
