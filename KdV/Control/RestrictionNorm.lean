module

public import KdV.Control.Spaces
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
@[expose] public section

open Set MeasureTheory FourierTransform

namespace KdV

noncomputable abbrev WholeL2 := Lp ℂ 2 (volume : Measure ℝ)
noncomputable def fourierWeight (s ξ : ℝ) := (1 + ξ^2) ^ (s/2)

def extensionNorms {T : ℝ} (s : ℝ) (u : IntervalL2 T) : Set ℝ :=
  {a | ∃ U W : WholeL2, (∀ᵐ t ∂intervalMeasure T, U t = (u t : ℂ)) ∧
    (∀ᵐ ξ ∂(volume : Measure ℝ), W ξ = fourierWeight s ξ • (𝓕 U) ξ) ∧ a = ‖W‖}

/-- This infimum is used only on inputs admitting a finite-norm extension. -/
noncomputable def restrictionNorm {T : ℝ} (s : ℝ) (u : IntervalL2 T) :=
  sInf (extensionNorms s u)

theorem le_fourierWeight {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) : 1 ≤ fourierWeight s ξ :=
  Real.one_le_rpow (by nlinarith [sq_nonneg ξ]) (by linarith)

theorem norm_le_extension {T s a : ℝ} (hs : 0 ≤ s) {u : IntervalL2 T}
    (ha : a ∈ extensionNorms s u) : ‖u‖ ≤ a := by
  obtain ⟨U, W, hu, hw, rfl⟩ := ha
  have hres : ‖u‖ ≤ ‖U‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp U).eLpNorm_ne_top
    refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable u) ?_).trans
      (eLpNorm_mono_measure (⇑U) Measure.restrict_le_self)
    filter_upwards [hu] with t ht
    simp [ht]
  calc
    ‖u‖ ≤ ‖U‖ := hres
    _ = ‖𝓕 U‖ := (Lp.norm_fourier_eq U).symm
    _ ≤ ‖W‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hw] with ξ hξ
      rw [hξ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_fourierWeight hs ξ))]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_fourierWeight hs ξ)

theorem norm_le_restrictionNorm {T s : ℝ} (hs : 0 ≤ s) (u : IntervalL2 T)
    (ext : (extensionNorms s u).Nonempty) : ‖u‖ ≤ restrictionNorm s u :=
  le_csInf ext fun _ ha => norm_le_extension hs ha

end KdV
