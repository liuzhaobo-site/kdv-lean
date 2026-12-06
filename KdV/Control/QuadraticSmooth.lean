module
public import KdV.Control.QuadraticFlow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace KdV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (B : E →L[ℝ] E →L[ℝ] E)

def quadraticResidual (v : E) := v - B v v

def quadraticTangent (v : E) : E →L[ℝ] E := B v + B.flip v

omit [CompleteSpace E] in
theorem quadraticTangent_bound (v : E) : ‖quadraticTangent B v‖ ≤ 2*‖B‖*‖v‖ := by
  calc
    _ ≤ ‖B v‖ + ‖B.flip v‖ := norm_add_le _ _
    _ ≤ ‖B‖*‖v‖ + ‖B.flip‖*‖v‖ := add_le_add (B.le_opNorm _) (B.flip.le_opNorm _)
    _ = _ := by rw [B.opNorm_flip]; ring

def quadraticLinearization (v : E) (hv : 2*‖B‖*‖v‖ < 1) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (quadraticTangent B v) ((quadraticTangent_bound B v).trans_lt hv))

theorem quadraticResidual_deriv (v : E) (hv : 2*‖B‖*‖v‖ < 1) :
    HasFDerivAt (quadraticResidual B) ((quadraticLinearization B v hv : E ≃L[ℝ] E) : E →L[ℝ] E) v := by
  let I := ContinuousLinearMap.id ℝ E
  have h : HasFDerivAt (fun x : E => x) I v := hasFDerivAt_id v
  convert h.sub (B.hasFDerivAt_of_bilinear h h) using 1
  · rfl
  · ext z; rfl

omit [CompleteSpace E] in
theorem quadraticResidual_smooth (n : WithTop ℕ∞) : ContDiff ℝ n (quadraticResidual B) :=
  contDiff_id.sub (B.contDiff.clm_apply contDiff_id)

/-- Smooth parameter dependence at any small mild solution branch that is
continuous at the base point. The same result holds at any finite order. -/
theorem quadratic_mild_contDiffAt {n : WithTop ℕ∞} {p : X} {u d : X → E}
    (hd : ContDiffAt ℝ n d p) (hu : ContinuousAt u p)
    (hm : ∀ᶠ z in 𝓝 p, u z = d z + B (u z) (u z))
    (hs : 2*‖B‖*‖u p‖ < 1) : ContDiffAt ℝ n u p := by
  let g := quadraticResidual B
  let D := quadraticLinearization B (u p) hs
  have hg : ContDiffAt ℝ ω g (u p) := (quadraticResidual_smooth B ω).contDiffAt
  have hD : HasFDerivAt g (D : E →L[ℝ] E) (u p) := quadraticResidual_deriv B _ hs
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let j := hg.localInverse hD hn
  have he : ∀ᶠ z in 𝓝 p, g (u z) = d z := by
    filter_upwards [hm] with z hz
    exact sub_eq_of_eq_add hz
  have hbase : g (u p) = d p := he.self_of_nhds
  have hJ : ContDiffAt ℝ n j (d p) := by
    rw [← hbase]; exact (hg.to_localInverse hD hn).of_le le_top
  have hinv : ∀ᶠ v in 𝓝 (u p), j (g v) = v := (hg.hasStrictFDerivAt' hD hn).eventually_left_inverse
  apply (hJ.comp p hd).congr_of_eventuallyEq
  filter_upwards [he,hu.tendsto.eventually hinv] with z hz hj
  exact hj.symm.trans (congrArg j hz)

/-- The continuity assumption follows from the contraction estimate whenever
the solutions stay in the common local uniqueness ball. -/
theorem quadratic_branch_contDiffAt {n : WithTop ℕ∞} {p : X} {u d : X → E} {R : ℝ}
    (hd : ContDiffAt ℝ n d p) (hR : ‖B‖*R ≤ 1/4)
    (hm : ∀ᶠ z in 𝓝 p, u z = d z + B (u z) (u z) ∧ ‖u z‖ ≤ R) :
    ContDiffAt ℝ n u p := by
  obtain ⟨hep,hp⟩ := hm.self_of_nhds
  have hs : 2*‖B‖*‖u p‖ < 1 := by nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg B)]
  apply quadratic_mild_contDiffAt B hd _ (hm.mono fun _ h => h.1) hs
  change Tendsto u (𝓝 p) (𝓝 (u p))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm,(Metric.tendsto_nhds.mp hd.continuousAt.tendsto) (ε/2) (by positivity)] with z hz hδ
  have hsum : ‖B‖*(‖u z‖+‖u p‖) ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hz.2 (norm_nonneg B),mul_le_mul_of_nonneg_left hp (norm_nonneg B)]
  have h := stable_quadratic_solution B hz.1 hep hsum
  rw [dist_eq_norm] at hδ ⊢
  linarith

end KdV
