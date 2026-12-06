module
public import KdV.Operator.PrincipalGraph
public import KdV.Paper.StrongEndpoints

public section
namespace KdV

/-- One short time for all exponents in the actual real slice of the
complex boundary operator's principal integral power graph. -/
theorem principal_failure_of_obstruction {L : ℝ} (hc : Critical L) (H : ObstructionAt L) :
    ∃ T₀>0, ∀ T, 0<T → T≤T₀ → ∀ s : ℝ, ∀ hs : 0≤s,
      ¬ StrongNull T s (kdVPrincipalInclusion hc s hs) ∧ ¬ StrongExact T s (kdVPrincipalInclusion hc s hs) := by
  obtain ⟨T₀,hT,h⟩ := strong_failure_of_obstruction H
  exact ⟨T₀,hT,fun T ht ht' s hs => h T ht ht' s hs (kdVPrincipalInclusion hc s hs) (kdVPrincipal_test hc hs)⟩

theorem principal_min_failure {L : ℝ} (hc : Critical L) (H : ObstructionAt L) :
    ∃ T₀>0, ∀ T, 0<T → T≤T₀ →
      IsLeast {s : ℝ | ∃ hs : 0 ≤ s, ¬ StrongNull T s (kdVPrincipalInclusion hc s hs)} 0 := by
  obtain ⟨T₀,hT,h⟩ := principal_failure_of_obstruction hc H
  exact ⟨T₀,hT,fun T ht ht' => ⟨⟨le_rfl,(h T ht ht' 0 le_rfl).1⟩,fun _ hz => hz.choose⟩⟩

end KdV
