module

public import KdV.Control.Primitive
@[expose] public section

noncomputable section
open MeasureTheory Set
namespace KdV

abbrev MixedL2 (T L : ℝ) := Lp (IntervalL2 L) 2 (intervalMeasure T)
abbrev EnergyPair (L T : ℝ) := OnSegment T (IntervalL2 L) × MixedL2 T L

/-- Two closed linear constraints: integrate the spatial gradient to get the
state at almost every time, and impose a vanishing integral at the right end. -/
def energyConstraints {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    EnergyPair L T →L[ℝ] MixedL2 T L × IntervalL2 T := by
  let first := ContinuousLinearMap.fst ℝ (OnSegment T (IntervalL2 L)) (MixedL2 T L)
  let grad := ContinuousLinearMap.snd ℝ (OnSegment T (IntervalL2 L)) (MixedL2 T L)
  exact (((profileToLp hT).comp first) - (((primitiveCLM hL).compLpL 2 (intervalMeasure T)).comp grad)).prod
    (((rightTraceCLM hL).compLpL 2 (intervalMeasure T)).comp grad)

abbrev EnergyBanach {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) := (energyConstraints hL hT).ker

instance energyComplete {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    CompleteSpace (EnergyBanach hL hT) :=
  (energyConstraints hL hT).isClosed_ker.isComplete.completeSpace_coe

theorem energyPair_iff {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a : EnergyPair L T) :
    a ∈ (energyConstraints hL hT).ker ↔
    ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (flattenProfile hT a.1 t) (a.2 t) := by
  let μ := intervalMeasure T
  let p := (primitiveCLM hL).compLpL 2 μ a.2
  let q := (rightTraceCLM hL).compLpL 2 μ a.2
  have hp := (primitiveCLM hL).coeFn_compLpL (μ := μ) (p := 2) a.2
  have hq := (rightTraceCLM hL).coeFn_compLpL (μ := μ) (p := 2) a.2
  have hz := Lp.coeFn_zero ℝ 2 μ
  change (profileToLp hT a.1 - p, q) = (0,0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨hy, htr⟩
    have hrep := profileToLp_ae hT a.1
    rw [hy] at hrep
    change ⇑q =ᵐ[μ] _ at hq
    rw [htr] at hq
    filter_upwards [hrep, hp, hq, hz] with t h₁ h₂ h₃ h₄
    exact (dirichletSlice_iff hL _ _).mpr ⟨h₁.symm.trans h₂,h₃.symm.trans h₄⟩
  · intro ha
    constructor
    · apply Lp.ext
      filter_upwards [profileToLp_ae hT a.1, hp, ha] with t hy hp' hs
      exact hy.trans (((dirichletSlice_iff hL _ _).mp hs).1.trans hp'.symm)
    · apply Lp.ext
      filter_upwards [hq,hz,ha] with t hq' hz' hs
      exact hq'.trans (((dirichletSlice_iff hL _ _).mp hs).2.trans hz'.symm)

def evalEnergy {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    EnergyBanach hL hT →L[ℝ] IntervalL2 L :=
  ((ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.fst ℝ _ _)).comp
    (energyConstraints hL hT).ker.subtypeL

/-- The paper's sum norm in terms of its two nested L² components. -/
def energyPaperNorm {L T : ℝ} (hT : 0 ≤ T) (a : EnergyPair L T) :=
  ‖a.1‖ + Real.sqrt (‖profileToLp hT a.1‖^2 + ‖a.2‖^2)

theorem energy_norm_compare {L T : ℝ} (hT : 0 ≤ T) (a : EnergyPair L T) :
    ‖a‖ ≤ energyPaperNorm hT a ∧ energyPaperNorm hT a ≤
      (2 + ‖(profileToLp hT : OnSegment T (IntervalL2 L) →L[ℝ] MixedL2 T L)‖)*‖a‖ := by
  let P : OnSegment T (IntervalL2 L) →L[ℝ] MixedL2 T L := profileToLp hT
  let w := ‖P a.1‖
  let g := ‖a.2‖
  have hrad := Real.sq_sqrt (add_nonneg (sq_nonneg w) (sq_nonneg g))
  have hs := Real.sqrt_nonneg (w^2+g^2)
  have hw : 0 ≤ w := norm_nonneg _
  have hg : 0 ≤ g := norm_nonneg _
  have hmax₁ : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
  have hmax₂ : g ≤ ‖a‖ := le_max_right _ _
  change ‖a‖ ≤ ‖a.1‖ + Real.sqrt (w^2 + g^2) ∧
    ‖a.1‖ + Real.sqrt (w^2 + g^2) ≤ (2 + ‖P‖)*‖a‖
  constructor
  · apply max_le (by linarith) (by
      have hgle : g ≤ Real.sqrt (w^2+g^2) := by nlinarith [sq_nonneg w]
      linarith [norm_nonneg a.1])
  · have hsum : Real.sqrt (w^2+g^2) ≤ w+g := by nlinarith [mul_nonneg hw hg]
    have hw' : w ≤ ‖P‖*‖a‖ := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmax₁ (norm_nonneg _))
    linarith

end KdV
