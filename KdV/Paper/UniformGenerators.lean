module
public import KdV.Control.LinearResponseGenerators
public import KdV.Paper.NeumannFlow

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set
namespace KdV

/-- Uniqueness of the actual forced weak problem among all energy-kernel states. -/
def ForcedEnergyUnique {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : Prop :=
  ∀ (d : LinearInput L T) (Y Z : EnergyBanach hL hT),
    flattenProfile hT Y.val.1 0 = d.1.1 → ForcedWeak L T d.1 d.2 (flattenProfile hT Y.val.1) →
    flattenProfile hT Z.val.1 0 = d.1.1 → ForcedWeak L T d.1 d.2 (flattenProfile hT Z.val.1) → Y = Z

theorem bounded_response_of_generators {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hT₁ : T ≤ 1)
    (G : ClassicalNeumannGenerators hL.le hT.le) (huniq : ForcedEnergyUnique hL.le hT.le) :
    ∃ R : LinearNeumannResponse hL.le hT.le,
      ‖R.data‖ ≤ 3*(2+Real.sqrt ((16+6*L)/3)) ∧ ‖R.source‖ ≤ 3*(2+Real.sqrt ((16+6*L)/3)) := by
  obtain ⟨F,hF,hw⟩ := G.boundedSolver hL hT hT₁
  let R := responseOfEnergySolver hL.le hT.le F hw huniq
  let C := 3*(2+Real.sqrt ((16+6*L)/3))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨R,R.data.opNorm_le_bound hC ?_,R.source.opNorm_le_bound hC ?_⟩
  · intro d
    change ‖F (d,0)‖ ≤ C*‖d‖
    calc
      _ ≤ ‖F‖ * ‖((d,0) : LinearInput L T)‖ := F.le_opNorm _
      _ ≤ C * ‖((d,0) : LinearInput L T)‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      _ = _ := by simp [Prod.norm_def]
  · intro q
    change ‖F (0,q)‖ ≤ C*‖q‖
    calc
      _ ≤ ‖F‖ * ‖((0,q) : LinearInput L T)‖ := F.le_opNorm _
      _ ≤ C * ‖((0,q) : LinearInput L T)‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      _ = _ := by simp [Prod.norm_def]

/-- Assemble one uniform family, using the same explicit constant for the
initial/boundary and distributed-source response operators at every 0<T≤1. -/
def uniformNeumannOfGenerators {L : ℝ} (hL : 0 < L)
    (G : ∀ T : ℝ, ∀ hT : T ∈ Ioc 0 1, ClassicalNeumannGenerators hL.le hT.1.le)
    (uniq : ∀ T : ℝ, ∀ hT : T ∈ Ioc 0 1, ForcedEnergyUnique hL.le hT.1.le)
    (caus : ∀ T : ℝ, ∀ hT : T ∈ Ioc 0 1, ∀ F : LinearNeumannResponse hL.le hT.1.le, F.Causal) :
    UniformLinearNeumann hL.le := by
  let R := fun T (ht : T ∈ Ioc 0 1) =>
    (bounded_response_of_generators hL ht.1 ht.2 (G T ht) (uniq T ht)).choose
  let C := 3*(2+Real.sqrt ((16+6*L)/3))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact {
    response := R
    dataBound := C
    sourceBound := C
    data_nonneg := hC
    source_nonneg := hC
    data_le := fun T ht => (bounded_response_of_generators hL ht.1 ht.2 (G T ht) (uniq T ht)).choose_spec.1
    source_le := fun T ht => (bounded_response_of_generators hL ht.1 ht.2 (G T ht) (uniq T ht)).choose_spec.2
    causal := fun T ht => caus T ht (R T ht) }

end KdV
