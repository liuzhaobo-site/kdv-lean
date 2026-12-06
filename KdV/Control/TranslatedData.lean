module
public import KdV.Control.EnergySpace
public import KdV.Lift.Profiles
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace KdV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ}

/-- Read a continuous time profile on a compact interval as a Bochner Lp class
on the open interval with Lebesgue measure. -/
def segmentLpCLM (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] :
    OnSegment T E →L[ℝ] Lp E p (intervalMeasure T) := by
  let π : C(ℝ,Icc (0:ℝ) T) := ⟨projIcc 0 T hT,continuous_projIcc⟩
  exact ((BoundedContinuousFunction.toLp p (intervalMeasure T) ℝ).comp
      (BoundedContinuousFunction.compContinuousCLM E ℝ π)).comp
        (ContinuousMap.linearIsometryBoundedOfCompact _ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem segmentLpCLM_ae (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] (u : OnSegment T E) :
    ⇑(segmentLpCLM hT p u) =ᵐ[intervalMeasure T] flattenProfile hT u := by
  apply BoundedContinuousFunction.coeFn_toLp

/-- Uniformly normed restriction t ↦ g(t+s) for every shift s. -/
def shiftedProfile (T : ℝ) (g : ℝ → E) (hg : Continuous g) (s : ℝ) : OnSegment T E :=
  ⟨fun t => g ((t:ℝ)+s),hg.comp (continuous_subtype_val.add continuous_const)⟩

omit [NormedSpace ℝ E] in
theorem shiftedProfile_cont (T : ℝ) (g : ℝ → E) (hg : Continuous g) :
    Continuous (shiftedProfile T g hg) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (hg.comp ((continuous_subtype_val.comp continuous_snd).add continuous_fst))

variable [CompleteSpace E]

theorem shiftedProfile_hasDerivAt (T : ℝ) {g : ℝ → E} (hg : Differentiable ℝ g)
    (hd : Continuous (deriv g)) (s : ℝ) : HasDerivAt (shiftedProfile T g hg.continuous)
      (shiftedProfile T (deriv g) hd s) s := by
  apply Lift.profile_hasDerivAt
  · exact hd.comp ((continuous_subtype_val.comp continuous_snd).add continuous_fst)
  · intro a t
    change HasDerivAt (fun v : ℝ => g ((t:ℝ)+v)) (deriv g ((t:ℝ)+a)) a
    simpa only [Function.comp_def,id_eq,one_smul] using
      (hg ((t:ℝ)+a)).hasDerivAt.scomp a ((hasDerivAt_id a).const_add (t:ℝ))

/-- The translated coefficient is C^n in the shift, in the sup norm, even
when its values themselves lie in a Banach space. -/
theorem shiftedProfile_contDiff (T : ℝ) (n : ℕ) {g : ℝ → E} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (shiftedProfile T g hg.continuous) := by
  induction n generalizing g with
  | zero => exact contDiff_zero.mpr (shiftedProfile_cont T g hg.continuous)
  | succ n ih =>
    let F := shiftedProfile T g hg.continuous
    change ContDiff ℝ (↑(n+1) : WithTop ℕ∞) F
    rw [Nat.cast_succ]
    have hg' : ContDiff ℝ ((n:WithTop ℕ∞)+1) g := by simpa only [Nat.cast_succ] using hg
    obtain ⟨hd,_,hc⟩ := contDiff_succ_iff_deriv.mp hg'
    have h := shiftedProfile_hasDerivAt T hd hc.continuous
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun s => (h s).differentiableAt,by simp,?_⟩
    rw [show deriv F = shiftedProfile T (deriv g) hc.continuous
      from funext (fun s => (h s).deriv)]
    exact ih hc

def shiftedLp (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] (g : ℝ → E) (hg : Continuous g) (s : ℝ) :=
  segmentLpCLM hT p (shiftedProfile T g hg s)

omit [CompleteSpace E] in
theorem shiftedLp_ae (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] (g : ℝ → E)
    (hg : Continuous g) (s : ℝ) :
    ⇑(shiftedLp hT p g hg s) =ᵐ[intervalMeasure T] fun t => g (t+s) := by
  filter_upwards [segmentLpCLM_ae hT p (shiftedProfile T g hg s),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
  exact ht.trans (by unfold flattenProfile; rw [projIcc_of_mem hT (Ioo_subset_Icc_self hmem)]; rfl)

theorem shiftedLp_contDiff (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ)
    {g : ℝ → E} (hg : ContDiff ℝ n g) : ContDiff ℝ n (shiftedLp hT p g hg.continuous) :=
  (segmentLpCLM (E := E) hT p).contDiff.comp (shiftedProfile_contDiff T n hg)

theorem shiftedLp_smooth (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)] {g : ℝ → E}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (shiftedLp hT p g hg.continuous) :=
  contDiff_infty.mpr (fun n => shiftedLp_contDiff hT p n (contDiff_infty.mp hg n))

end KdV
