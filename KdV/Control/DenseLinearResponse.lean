module
public import KdV.Control.WeakLimit
public import KdV.Control.AdjointHigher
public import KdV.Control.Density
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set
namespace KdV

theorem exactForcedWeak_closed {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsClosed {z : LinearInput L T × EnergyBanach hL.le hT.le |
      flattenProfile hT.le z.2.val.1 0 = z.1.1.1 ∧
      ForcedWeak L T z.1.1 z.1.2 (flattenProfile hT.le z.2.val.1)} := by
  let e := evalEnergy hL.le hT.le (projIcc 0 T hT.le 0)
  have h₀ : IsClosed {z : LinearInput L T × EnergyBanach hL.le hT.le | e z.2 = z.1.1.1} :=
    isClosed_eq (e.continuous.comp continuous_snd) (continuous_fst.comp (continuous_fst.comp continuous_fst))
  refine h₀.inter ?_
  change IsClosed {z : LinearInput L T × EnergyBanach hL.le hT.le |
    ∀ φ, ∀ _ : AdjointTest L T φ, testResidual hL.le hT.le φ z = 0}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro φ
  apply isClosed_iInter
  intro hφ
  exact isClosed_eq (testResidual_cont hL hT hφ (adjoint_third_spatial_cont hL hT hφ))
    continuous_const

/-- Smooth compact supports for the initial profile, the Neumann trace and any
dense subspace of compatible interior sources make a dense data subspace. -/
theorem denseNeumannInput (L T : ℝ) (S : Submodule ℝ (KdVForcing L T)) (hS : Dense (S : Set (KdVForcing L T))) :
    Dense (((smoothSubspace L).prod (smoothSubspace T)).prod S : Set (LinearInput L T)) :=
  ((smoothControls_dense L).prod (smoothControls_dense T)).prod hS

/-- A bounded linear classical solver on dense compatible data determines one
bounded energy solver. Its limits satisfy the initial trace and every C³ test. -/
theorem extendLinearNeumann {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (S : Submodule ℝ (LinearInput L T)) (hd : Dense (S : Set (LinearInput L T)))
    (A : S →ₗ[ℝ] EnergyBanach hL.le hT.le) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s : S, ‖A s‖ ≤ K*‖s.val‖)
    (hw : ∀ s : S, flattenProfile hT.le (A s).val.1 0 = s.val.1.1 ∧
      ForcedWeak L T s.val.1 s.val.2 (flattenProfile hT.le (A s).val.1)) :
    ∃ F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
      ‖F‖ ≤ K ∧ (∀ s : S, F s.val = A s) ∧
      (∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
        ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1)) ∧
      (∀ G : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
        (∀ s : S, G s.val = A s) → G = F) := by
  let F := A.extendOfNorm S.subtype
  have hr : DenseRange S.subtype := hd.denseRange_val
  have he (s : S) : F s.val = A s := LinearMap.extendOfNorm_eq hr ⟨K,hb⟩ s
  refine ⟨F, LinearMap.opNorm_extendOfNorm_le hr hK hb,he,?_,?_⟩
  · intro d
    let P := fun d : LinearInput L T => flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
      ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1)
    have hc : IsClosed {d | P d} := (exactForcedWeak_closed hL hT).preimage (continuous_id.prodMk F.continuous)
    refine hr.induction_on (p := P) d hc ?_
    intro s
    change flattenProfile hT.le (F s.val).val.1 0 = s.val.1.1 ∧
      ForcedWeak L T s.val.1 s.val.2 (flattenProfile hT.le (F s.val).val.1)
    rw [he s]; exact hw s
  · intro G hG
    symm
    apply LinearMap.extendOfNorm_unique hr K hb G
    exact LinearMap.ext hG

/-- If the linear weak problem has at most one solution for each input, the
bounded extension yields the data/source split used by the nonlinear flow. -/
def responseOfEnergySolver {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (F : LinearInput L T →L[ℝ] EnergyBanach hL hT)
    (hw : ∀ d, flattenProfile hT (F d).val.1 0 = d.1.1 ∧
      ForcedWeak L T d.1 d.2 (flattenProfile hT (F d).val.1))
    (uniq : ∀ (d : LinearInput L T) (Y Z : EnergyBanach hL hT),
      flattenProfile hT Y.val.1 0 = d.1.1 → ForcedWeak L T d.1 d.2 (flattenProfile hT Y.val.1) →
      flattenProfile hT Z.val.1 0 = d.1.1 → ForcedWeak L T d.1 d.2 (flattenProfile hT Z.val.1) → Y = Z) :
    LinearNeumannResponse hL hT where
  data := F.comp (ContinuousLinearMap.inl ℝ _ _)
  source := F.comp (ContinuousLinearMap.inr ℝ _ _)
  represents := by
    intro d q Y
    change Y = F (d,0) + F (0,q) ↔ _
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    constructor
    · rintro rfl; exact hw (d,q)
    · intro h; exact uniq (d,q) Y _ h.1 h.2 (hw (d,q)).1 (hw (d,q)).2

end KdV
