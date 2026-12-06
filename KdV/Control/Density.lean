module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic.NormNum
public import KdV.Control.Spaces

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions

namespace KdV

/-- Localization to (0,T) is enforced by the test function's topological support. -/
theorem smoothControls_dense (T : ℝ) : Dense (smoothSubspace T : Set (IntervalL2 T)) := by
  let S := smoothSubspace T
  have hperp : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    change f = 0
    apply Lp.ext
    apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
    have hloc := ((Lp.memLp f).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).locallyIntegrableOn (Ioo 0 T)
    have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro g hdiff hcomp hsupp
      let G : SmoothInput T := ⟨g, hdiff, hcomp, hsupp⟩
      let u := (smooth_memLp G).toLp
      have he : ⇑u =ᵐ[intervalMeasure T] g := (smooth_memLp G).coeFn_toLp
      have hi := hf u (show u ∈ S from ⟨G, he⟩)
      rw [MeasureTheory.L2.inner_def] at hi
      refine Eq.trans (integral_congr_ae ?_) hi
      filter_upwards [he] with x hx
      simp [hx, mul_comm])
    filter_upwards [h, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxI
    exact hx hxI
  have htop : S.topologicalClosure = ⊤ := by
    rw [← S.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]
  intro f
  change f ∈ S.topologicalClosure
  rw [htop]
  trivial

end KdV
