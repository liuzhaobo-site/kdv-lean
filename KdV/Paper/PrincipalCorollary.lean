module
public import KdV.Paper.Main
public import KdV.Paper.PrincipalEndpoints

public section
namespace KdV

/-- Corollary 1.2 for the real graph of the specified complex KdV operator.
One time works simultaneously for all orders and the attained least order. -/
theorem paper_principal_corollary (L : ℝ) (hc : Critical L) :
    ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      (∀ s : ℝ, ∀ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs) ∧
        ¬ StrongExact T s (kdVPrincipalInclusion hc s hs)) ∧
      IsLeast {s : ℝ | ∃ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs)} 0 := by
  obtain ⟨T₀,h₀,h⟩ := principal_failure_of_obstruction hc (paper_obstruction L hc)
  refine ⟨T₀,h₀,fun T ht hT => ⟨h T ht hT,?_,fun _ hz => hz.choose⟩⟩
  exact ⟨le_rfl,(h T ht hT 0 le_rfl).1⟩

end KdV
