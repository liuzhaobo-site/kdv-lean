module

public import KdV.Control.Density
public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace KdV

/-- A nonzero real spatial mode has a real test direction with pairing exactly one. -/
theorem normalized_direction {L : ℝ} {θ : IntervalL2 L} (hθ : θ ≠ 0) :
    ∃ ψ : SmoothInput L, ⟪(smooth_memLp ψ).toLp, θ⟫ = 1 := by
  have hex : ∃ u ∈ smoothSubspace L, ⟪u, θ⟫ ≠ 0 := by
    by_contra! h
    have hcl : IsClosed {u : IntervalL2 L | ⟪u, θ⟫ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hzero := closure_minimal (show (smoothSubspace L : Set (IntervalL2 L)) ⊆
      {u | ⟪u, θ⟫ = 0} from h) hcl ((smoothControls_dense L) θ)
    exact hθ (inner_self_eq_zero.mp hzero)
  obtain ⟨u, ⟨g, hg⟩, hn⟩ := hex
  let a := (⟪u, θ⟫)⁻¹
  refine ⟨a • g, ?_⟩
  have heq : (smooth_memLp (a • g)).toLp = a • u := by
    apply Lp.ext
    exact (smooth_memLp (a • g)).coeFn_toLp.trans
      ((hg.symm.const_smul a).trans (Lp.coeFn_smul a u).symm)
  rw [heq, real_inner_smul_left, inv_mul_cancel₀ hn]

end KdV
