module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Set MeasureTheory
open scoped Distributions

namespace KdV

def intervalOpen (b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo 0 b, isOpen_Ioo⟩

noncomputable abbrev intervalMeasure (b : ℝ) := (volume : Measure ℝ).restrict (Ioo 0 b)
noncomputable abbrev IntervalL2 (b : ℝ) := Lp ℝ 2 (intervalMeasure b)
abbrev SmoothInput (b : ℝ) := 𝓓(intervalOpen b, ℝ)

theorem smooth_memLp {b : ℝ} (g : SmoothInput b) : MemLp g 2 (intervalMeasure b) :=
  g.contDiff.continuous.memLp_of_hasCompactSupport g.hasCompactSupport

/-- Smooth controls, represented by equivalence classes modulo a.e. equality. -/
def smoothSubspace (b : ℝ) : Submodule ℝ (IntervalL2 b) where
  carrier := {u | ∃ g : SmoothInput b, ⇑u =ᵐ[intervalMeasure b] g}
  zero_mem' := ⟨0, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro u v ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g+h, (Lp.coeFn_add u v).trans (hg.add hh)⟩
  smul_mem' := by
    rintro c u ⟨g, hg⟩
    exact ⟨c • g, (Lp.coeFn_smul c u).trans (hg.const_smul c)⟩

end KdV
