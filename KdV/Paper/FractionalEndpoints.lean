module

public import KdV.Operator.PowerUniqueness
public import KdV.Paper.StrongEndpoints

public section

namespace KdV

/-- For the concrete real regularized-power graph, only the energy obstruction
remains as an input. The time is chosen before the real exponent. -/
theorem fractional_failure_of_obstruction {L : ℝ} (hc : Critical L) (H : ObstructionAt L) :
    ∃ R : ShiftFamily L, ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ → ∀ s : ℝ, 0 ≤ s →
      ¬ StrongNull T s (R.inclusion s) ∧ ¬ StrongExact T s (R.inclusion s) := by
  obtain ⟨R⟩ := shifts_exist hc
  obtain ⟨T₀,hT₀,hfail⟩ := strong_failure_of_obstruction H
  exact ⟨R,T₀,hT₀,fun T hT hshort s hs =>
    hfail T hT hshort s hs (R.inclusion s) (R.test_mem_power hs)⟩

/-- The least nonnegative exponent is attained at zero in this endpoint model. -/
theorem min_fractional_failure {L : ℝ} (hc : Critical L) (H : ObstructionAt L) :
    ∃ R : ShiftFamily L, ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      IsLeast {s : ℝ | 0 ≤ s ∧ ¬ StrongNull T s (R.inclusion s)} 0 := by
  obtain ⟨R,T₀,hT₀,h⟩ := fractional_failure_of_obstruction hc H
  exact ⟨R,T₀,hT₀,fun T ht hshort => ⟨⟨le_rfl,(h T ht hshort 0 le_rfl).1⟩,fun _ hs => hs.1⟩⟩

end KdV
