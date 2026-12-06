module
public import KdV.Control.DenseLinearResponse
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 700000
open MeasureTheory Set
namespace KdV

/-- The simple tensor a(t)v(x) in Bochner L¹, using the L² norm on each factor. -/
def sourceTensor {L T : ℝ} (a : IntervalL2 T) (v : IntervalL2 L) : KdVForcing L T :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] IntervalL2 L →L[ℝ] IntervalL2 L).holderL
    (intervalMeasure T) 2 2 1 a (Lp.const 2 (intervalMeasure T) v)

theorem sourceTensor_cont (L T : ℝ) :
    Continuous (fun p : IntervalL2 T × IntervalL2 L => sourceTensor p.1 p.2) := by
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] IntervalL2 L →L[ℝ] IntervalL2 L).holderL
    (intervalMeasure T) 2 2 1
  let V : IntervalL2 L →L[ℝ] MixedL2 T L := Lp.constL 2 (intervalMeasure T) ℝ
  change Continuous (fun p : IntervalL2 T × IntervalL2 L => M p.1 (V p.2))
  have hM : Continuous (fun w : IntervalL2 T × MixedL2 T L => M w.1 w.2) := M.continuous₂
  have hV : Continuous (fun w : IntervalL2 T × IntervalL2 L => (w.1,V w.2)) :=
    continuous_fst.prodMk (V.continuous.comp continuous_snd)
  exact hM.comp (f := fun w : IntervalL2 T × IntervalL2 L => (w.1,V w.2)) hV

theorem sourceTensor_ae {L T : ℝ} (a : IntervalL2 T) (v : IntervalL2 L) :
    ⇑(sourceTensor a v) =ᵐ[intervalMeasure T] fun t => a t • v := by
  let B : ℝ →L[ℝ] IntervalL2 L →L[ℝ] IntervalL2 L := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [B.coeFn_holder (r := 1) a (Lp.const 2 (intervalMeasure T) v),
    Lp.coeFn_const 2 (intervalMeasure T) v] with t ht hv
  exact ht.trans (by rw [hv]; rfl)

/-- Finite sums of tensors of time and space smooth functions supported strictly
inside the two open intervals. All derivatives vanish near the rectangle boundary. -/
def smoothForcings (L T : ℝ) : Submodule ℝ (KdVForcing L T) :=
  Submodule.span ℝ {z | ∃ (a : IntervalL2 T) (v : IntervalL2 L),
    a ∈ smoothSubspace T ∧ v ∈ smoothSubspace L ∧ z = sourceTensor a v}

theorem smoothForcings_dense (L T : ℝ) : Dense (smoothForcings L T : Set (KdVForcing L T)) := by
  let S := (smoothForcings L T).topologicalClosure
  have hs : IsClosed (S : Set (KdVForcing L T)) := isClosed_closure
  have hall (a : IntervalL2 T) (v : IntervalL2 L) : sourceTensor a v ∈ S := by
    let f := fun p : IntervalL2 T × IntervalL2 L => sourceTensor p.1 p.2
    have hpre : IsClosed (f ⁻¹' (S : Set (KdVForcing L T))) := hs.preimage (sourceTensor_cont L T)
    have hsub : (smoothSubspace T : Set (IntervalL2 T)) ×ˢ (smoothSubspace L : Set (IntervalL2 L)) ⊆
        f ⁻¹' (S : Set (KdVForcing L T)) := by
      intro p hp
      change sourceTensor p.1 p.2 ∈ S
      apply (smoothForcings L T).le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨p.1,p.2,hp.1,hp.2,rfl⟩
    change (a,v) ∈ f ⁻¹' (S : Set (KdVForcing L T))
    have h : Dense ((smoothSubspace T : Set (IntervalL2 T)) ×ˢ (smoothSubspace L : Set (IntervalL2 L))) :=
      (smoothControls_dense T).prod (smoothControls_dense L)
    exact (closure_minimal hsub hpre) (a := (a,v)) (h (a,v))
  intro z
  change z ∈ S
  refine Lp.induction (p := 1) (μ := intervalMeasure T) (by simp) (fun z => z ∈ S) ?_ ?_ hs z
  · intro v U hU hμ
    let a := indicatorConstLp 2 hU hμ.ne (1:ℝ)
    have he : sourceTensor a v = indicatorConstLp 1 hU hμ.ne v := by
      apply Lp.ext
      filter_upwards [sourceTensor_ae a v,indicatorConstLp_coeFn (p := 2) (hs := hU) (hμs := hμ.ne) (c := (1:ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := hU) (hμs := hμ.ne) (c := v)] with t h₁ h₂ h₃
      change a t = _ at h₂
      rw [h₁,h₂,h₃]
      by_cases ht : t ∈ U <;> simp [ht]
    change indicatorConstLp 1 hU hμ.ne v ∈ S
    rw [← he]; exact hall a v
  · intro f g hf hg _ ha hb; exact S.add_mem ha hb

theorem compatibleInput_dense (L T : ℝ) :
    Dense (((smoothSubspace L).prod (smoothSubspace T)).prod (smoothForcings L T) : Set (LinearInput L T)) :=
  denseNeumannInput L T _ (smoothForcings_dense L T)

end KdV
