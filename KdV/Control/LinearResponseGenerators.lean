module
public import KdV.Control.SmoothLinearExtension

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set
namespace KdV

abbrev HasClassicalNeumann {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (d : LinearInput L T) : Prop :=
  ∃ a, Nonempty (ClassicalNeumannRep hL hT d a)

namespace HasClassicalNeumann
variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} {d e : LinearInput L T}

theorem add (h : HasClassicalNeumann hL hT d) (k : HasClassicalNeumann hL hT e) :
    HasClassicalNeumann hL hT (d+e) := by
  obtain ⟨a,⟨r⟩⟩ := h
  obtain ⟨b,⟨s⟩⟩ := k
  exact ⟨a+b,⟨r.add s⟩⟩

theorem smul (c : ℝ) (h : HasClassicalNeumann hL hT d) :
    HasClassicalNeumann hL hT (c • d) := by
  obtain ⟨a,⟨r⟩⟩ := h
  exact ⟨c • a,⟨r.smul c⟩⟩

end HasClassicalNeumann

abbrev initialInput {L : ℝ} (T : ℝ) (w : IntervalL2 L) : LinearInput L T := ((w,0),0)
abbrev controlInput (L : ℝ) {T : ℝ} (u : IntervalL2 T) : LinearInput L T := ((0,u),0)
abbrev sourceInput {L T : ℝ} (f : KdVForcing L T) : LinearInput L T := ((0,0),f)

/-- Only the three smooth pure problems are required. The interior forcing
problem is posed on a single separated tensor, before taking a linear span. -/
structure ClassicalNeumannGenerators {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : Prop where
  initial : ∀ ψ : SmoothInput L, HasClassicalNeumann hL hT (initialInput T (smooth_memLp ψ).toLp)
  control : ∀ u : SmoothInput T, HasClassicalNeumann hL hT (controlInput L (smooth_memLp u).toLp)
  tensor : ∀ (b : SmoothInput T) (v : SmoothInput L), HasClassicalNeumann hL hT
    (sourceInput (sourceTensor (smooth_memLp b).toLp (smooth_memLp v).toLp))

/-- Actual representatives of an elementary volume source in both variables. -/
theorem testTensor_ae {L T : ℝ} (b : SmoothInput T) (v : SmoothInput L) :
    ∀ᵐ t ∂intervalMeasure T, ⇑(sourceTensor (smooth_memLp b).toLp (smooth_memLp v).toLp t)
       =ᵐ[intervalMeasure L] fun x => b t * v x := by
  filter_upwards [sourceTensor_ae (smooth_memLp b).toLp (smooth_memLp v).toLp,
    (smooth_memLp b).coeFn_toLp] with t ht hb
  rw [ht,hb]
  filter_upwards [Lp.coeFn_smul (b t) (smooth_memLp v).toLp,(smooth_memLp v).coeFn_toLp] with x hx hv
  simp only [hx,Pi.smul_apply,hv,smul_eq_mul]

namespace ClassicalNeumannGenerators

theorem onCompatible {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (G : ClassicalNeumannGenerators hL hT) :
    ∀ d : compatibleData L T, HasClassicalNeumann hL hT d.val := by
  have hi {w : IntervalL2 L} (hm : w ∈ smoothSubspace L) : HasClassicalNeumann hL hT (initialInput T w) := by
    obtain ⟨ψ,hψ⟩ := hm
    have he := Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
    rw [he]; exact G.initial ψ
  have hc {u : IntervalL2 T} (hm : u ∈ smoothSubspace T) : HasClassicalNeumann hL hT (controlInput L u) := by
    obtain ⟨ψ,hψ⟩ := hm
    have he := Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
    rw [he]; exact G.control ψ
  have hq {q : KdVForcing L T} (hm : q ∈ smoothForcings L T) :
      HasClassicalNeumann hL hT (sourceInput q) := by
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,v,hb,hv,rfl⟩ := hz
      obtain ⟨β,hβ⟩ := hb
      obtain ⟨ν,hν⟩ := hv
      rw [Lp.ext (hβ.trans (smooth_memLp β).coeFn_toLp.symm),
        Lp.ext (hν.trans (smooth_memLp ν).coeFn_toLp.symm)]
      exact G.tensor β ν
    | zero =>
      have h := (G.initial (0 : SmoothInput L)).smul 0
      change HasClassicalNeumann hL hT (0 : LinearInput L T)
      simpa only [zero_smul] using h
    | add x y _ _ hx hy =>
      simpa only [sourceInput,Prod.mk_add_mk,add_zero] using hx.add hy
    | smul c x _ hx =>
      simpa only [sourceInput,Prod.smul_mk,smul_zero] using hx.smul c
  intro d
  obtain ⟨⟨⟨w,u⟩,q⟩,hm⟩ := d
  have h₁ := hi hm.1.1
  have h₂ := hc hm.1.2
  have h₃ := hq hm.2
  simpa only [initialInput,controlInput,sourceInput,Prod.mk_add_mk,add_zero,zero_add] using (h₁.add h₂).add h₃

/-- The energy bound is uniform for all durations no larger than one. -/
theorem boundedSolver {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hT₁ : T ≤ 1)
    (G : ClassicalNeumannGenerators hL.le hT.le) :
    ∃ F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
      ‖F‖ ≤ 3*(2+Real.sqrt ((16+6*L)/3)) ∧ ∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
        ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1) :=
  boundedSolverOfCompatibleExistence hL hT hT₁ G.onCompatible

theorem uniformly_bounded_solvers {L : ℝ} (hL : 0 < L)
    (G : ∀ T : ℝ, ∀ hT : 0 < T, T ≤ 1 → ClassicalNeumannGenerators hL.le hT.le) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ hT : 0 < T, T ≤ 1 →
      ∃ F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
        ‖F‖ ≤ C ∧ ∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
          ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1) := by
  refine ⟨3*(2+Real.sqrt ((16+6*L)/3)),by positivity,?_⟩
  intro T hT hT₁
  exact (G T hT hT₁).boundedSolver hL hT hT₁

end ClassicalNeumannGenerators
end KdV
