module
public import KdV.Control.EnergyTimeRegularity
public import KdV.Control.NonlinearNeumann

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace KdV

/-- Nguyen's energy test formulation with an unrestricted spatial H¹ slice.
All boundary and initial data enter through the integral identity. -/
def NguyenSolution {L T : ℝ} (d : NeumannData L T) (y : ℝ → IntervalL2 L) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ MemLp y 2 (intervalMeasure T) ∧
  ∃ p : ℝ → IntervalL2 L, MemLp p 2 (intervalMeasure T) ∧
    (∀ᵐ t ∂intervalMeasure T, HasIntervalWeakDeriv L (y t) (p t)) ∧ WeakIdentity L T d.1 d.2 y p

theorem EnergySolution.nguyen {L T : ℝ} (hL : 0 < L) {d : NeumannData L T} {y : ℝ → IntervalL2 L}
    (h : EnergySolution L T d.1 d.2 y) : NguyenSolution d y := by
  obtain ⟨cy,_,hy,p,hp,hw,hi⟩ := h
  exact ⟨cy,hy,p,hp,hw.mono (fun _ ha => ha.weak hL),hi⟩

/-- Comparison with the linear response at the trajectory's own nonlinear
forcing recovers both homogeneous Dirichlet traces, including the given
weak derivative, and the initial trace in spatial L². -/
theorem nguyen_recover_traces {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (d : NeumannData L T)
    {y p : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T)) (hy : MemLp y 2 (intervalMeasure T))
    (hp : MemLp p 2 (intervalMeasure T)) (dw : ∀ᵐ t ∂intervalMeasure T, HasIntervalWeakDeriv L (y t) (p t))
    (hw : WeakIdentity L T d.1 d.2 y p)
    (q : KdVForcing L T) (hf : ForcedWeak L T d q y)
    (F : LinearNeumannResponse hL.le hT.le)
    (unique : ForcedWeak L T d q y → ∀ v : ℝ → IntervalL2 L, ContinuousOn v (Icc 0 T) → ForcedWeak L T d q v → EqOn y v (Icc 0 T)) :
    EnergySolution L T d.1 d.2 y := by
  let V := F.data d + F.source q
  have Hv := (F.represents d q V).mp rfl
  have eqv := unique hf (energyCurve V) ((V.val.1.continuous.comp continuous_projIcc).continuousOn) Hv.2
  refine ⟨cy,(eqv (left_mem_Icc.mpr hT.le)).trans Hv.1,hy,p,hp,?_,hw⟩
  filter_upwards [dw,(energyPair_iff hL.le hT.le V.val).mp V.property,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hD hV ht
  have he := eqv (Ioo_subset_Icc_self ht)
  change DirichletSlice L (energyCurve V t) (V.val.2 t) at hV
  rw [he] at hD ⊢
  have hg := Lp.ext (HasIntervalWeakDeriv.unique (Lp.memLp (p t)) (Lp.memLp (V.val.2 t)) hD (hV.weak hL))
  exact hg ▸ hV

end KdV
