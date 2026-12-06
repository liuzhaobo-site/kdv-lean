module

public import KdV.Control.Density

public section

open Set Filter MeasureTheory
open scoped Topology

namespace KdV

theorem approximate_inside_ball {T η : ℝ} {u : IntervalL2 T} (hu : ‖u‖ < η) :
    ∃ v : ℕ → IntervalL2 T,
      (∀ n, ‖v n‖ < η ∧ v n ∈ smoothSubspace T) ∧ Tendsto v atTop (𝓝 u) := by
  have hop : IsOpen {v : IntervalL2 T | ‖v‖ < η} := isOpen_lt continuous_norm continuous_const
  exact mem_closure_iff_seq_limit.mp ((smoothControls_dense T).open_subset_closure_inter hop hu)

theorem lowerBound_of_smooth {T η bound : ℝ} {X : Type*} [NormedAddCommGroup X]
    {terminal : IntervalL2 T → X}
    (hc : ContinuousOn terminal {u | ‖u‖ < η})
    (hs : ∀ u ∈ smoothSubspace T, ‖u‖ < η → bound ≤ ‖terminal u‖)
    {u : IntervalL2 T} (hu : ‖u‖ < η) : bound ≤ ‖terminal u‖ := by
  obtain ⟨v, hv, hlim⟩ := approximate_inside_ball hu
  have ht : Tendsto v atTop (𝓝[{u : IntervalL2 T | ‖u‖ < η}] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hv n).1⟩
  exact ge_of_tendsto' ((hc u hu).tendsto.comp ht).norm (fun n => hs _ (hv n).2 (hv n).1)

end KdV
