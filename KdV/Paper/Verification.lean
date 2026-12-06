module

public import KdV.Paper.CylinderExistence
public import KdV.Paper.FractionalEndpoints
@[expose] public section

namespace KdV

theorem critical_length_pos {L : ℝ} (hc : Critical L) : 0 < L := by
  obtain ⟨k,l,hk,_,_,rfl⟩ := hc
  exact Spectrum.length_pos hk

/-- Linear boundary well-posedness and causal forcing, with estimates uniform
in the length of each short time interval. -/
def LinearPDEInput : Prop :=
  ∀ L, ∀ hc : Critical L, Nonempty (UniformLinearNeumann (critical_length_pos hc).le)

/-- Classical PDE existence for smooth compatible data, on the entire time interval. -/
def ClassicalPDEInput : Prop :=
  ∀ L, Critical L → ∃ r > 0, SmoothCylinderExistence L r

/-- Both statements for the concrete Balakrishnan endpoint domains. -/
def FractionalCorollary : Prop :=
  ∀ L, Critical L → ∃ R : ShiftFamily L, ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
    (∀ s : ℝ, 0 ≤ s → ¬ StrongNull T s (R.inclusion s) ∧ ¬ StrongExact T s (R.inclusion s)) ∧
    IsLeast {s : ℝ | 0 ≤ s ∧ ¬ StrongNull T s (R.inclusion s)} 0

theorem corollary_of_theorem11 (H : Theorem11) : FractionalCorollary := by
  intro L hc
  obtain ⟨R,T₀,hT₀,h⟩ := fractional_failure_of_obstruction hc (H L hc)
  refine ⟨R,T₀,hT₀,?_⟩
  intro T ht hshort
  exact ⟨h T ht hshort,⟨⟨le_rfl,(h T ht hshort 0 le_rfl).1⟩,fun _ hs => hs.1⟩⟩

/-- No spectral, lift, monotonicity, nonlinear solution, endpoint continuity,
or fractional membership hypotheses occur as inputs to this assembly. -/
theorem paper_of_linear_and_classical (linear : LinearPDEInput) (classical : ClassicalPDEInput) :
    Theorem11 ∧ FractionalCorollary := by
  have H : Theorem11 := main_of_linear_and_cylinder (fun L hc _ => linear L hc) classical
  exact ⟨H,corollary_of_theorem11 H⟩

end KdV
