module
public import KdV.Control.SobolevRepresentative
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- Vanishes exactly on the graph of the closed interval weak derivative. -/
def sobolevResidual {L : ℝ} (hL : 0 ≤ L) :
    (IntervalL2 L × IntervalL2 L) →L[ℝ] IntervalL2 L :=
  ContinuousLinearMap.fst ℝ _ _ - (profileToLp hL).comp (sobolevProfile hL)

theorem weakDeriv_iff_residual {L : ℝ} (hL : 0 < L) (a b : IntervalL2 L) :
    HasIntervalWeakDeriv L a b ↔ sobolevResidual hL.le (a,b) = 0 := by
  change _ ↔ a - profileToLp hL.le (sobolevProfile hL.le (a,b)) = 0
  rw [sub_eq_zero]
  constructor
  · exact fun hw => Lp.ext ((sobolevProfile_ae hL a b hw).trans (profileToLp_ae hL.le _).symm)
  · intro he
    apply (weakDeriv_iff_primitive hL (Lp.memLp a) (Lp.memLp b)).mpr
    refine ⟨(1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b)),?_⟩
    have ha : ⇑a =ᵐ[intervalMeasure L] flattenProfile hL.le (sobolevProfile hL.le (a,b)) := by
      apply Filter.EventuallyEq.trans _ (profileToLp_ae hL.le _)
      exact .of_forall (fun x => congrArg (fun z : IntervalL2 L => z x) he)
    filter_upwards [ha,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
    rw [hx]
    change ((1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b)))*1 +
      integralAt (projIcc 0 L hL.le x) b = _
    rw [mul_one,integralAt_eq,projIcc_of_mem hL.le (Ioo_subset_Icc_self hi)]
    rfl

theorem weakDeriv_curve_derivative {L T t : ℝ} (hL : 0 < L) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (a b : ℝ → IntervalL2 L) (da db : IntervalL2 L) (ha : HasDerivWithinAt a da (Icc 0 T) t)
    (hb : HasDerivWithinAt b db (Icc 0 T) t)
    (h : ∀ s ∈ Icc 0 T, HasIntervalWeakDeriv L (a s) (b s)) : HasIntervalWeakDeriv L da db := by
  apply (weakDeriv_iff_residual hL _ _).mpr
  have hd : HasDerivWithinAt (fun s => sobolevResidual hL.le (a s,b s)) (sobolevResidual hL.le (da,db)) (Icc 0 T) t :=
    (sobolevResidual hL.le).hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk hb)
  have hz : HasDerivWithinAt (fun _ : ℝ => (0:IntervalL2 L)) (sobolevResidual hL.le (da,db)) (Icc 0 T) t :=
    hd.congr_of_mem (fun s hs => ((weakDeriv_iff_residual hL _ _).mp (h s hs)).symm) ht
  simpa using (hz.derivWithin (uniqueDiffOn_Icc hT _ ht)).symm

/-- If the whole image of a bounded linear map lies in H¹, its weak
derivative is another bounded linear map on the same Banach space. -/
theorem bounded_weakDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) (A : E →L[ℝ] IntervalL2 L)
    (H : ∀ x, ∃ b : IntervalL2 L, HasIntervalWeakDeriv L (A x) b) :
    ∃ B : E →L[ℝ] IntervalL2 L, ∀ x, HasIntervalWeakDeriv L (A x) (B x) := by
  choose B hB using H
  let W := sobolevResidual hL.le
  have hz (x) : W (A x,B x) = 0 := (weakDeriv_iff_residual hL _ _).mp (hB x)
  have uniq (x : E) (b : IntervalL2 L) : W (A x,b) = 0 ↔ b = B x := by
    constructor
    · intro h
      exact Lp.ext (((weakDeriv_iff_residual hL _ _).mpr h).unique (Lp.memLp b) (Lp.memLp _) (hB x))
    · rintro rfl
      exact hz x
  let D : E →ₗ[ℝ] IntervalL2 L :=
    { toFun := B
      map_add' := by
        intro x y
        apply Eq.symm
        apply (uniq _ _).mp
        rw [map_add]
        change W ((A x,B x)+(A y,B y)) = 0
        rw [map_add,hz,hz,add_zero]
      map_smul' := by
        intro c x
        apply Eq.symm
        apply (uniq _ _).mp
        rw [map_smul]
        change W (c • (A x,B x)) = 0
        rw [map_smul,hz,smul_zero] }
  have hgraph : (D.graph : Set (E × IntervalL2 L)) = {p | W (A p.1,p.2) = 0} := by
    ext p
    exact (D.mem_graph_iff p).trans (uniq _ _).symm
  have hclosed : IsClosed (D.graph : Set (E × IntervalL2 L)) := by
    rw [hgraph]
    exact isClosed_eq (W.continuous.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)) continuous_const
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hclosed,hB⟩

end KdV
