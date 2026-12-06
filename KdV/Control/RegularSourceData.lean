module

public import KdV.Control.NeumannLifting
@[expose] public section
noncomputable section
open Set MeasureTheory

namespace KdV

/-- Pointwise source accompanying a regular graph orbit. -/
structure RegularSourceData (L T : ℝ) (q q' : ℝ → IntervalL2 L) where
  field : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry field)
  time : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t
  contRate : ContinuousOn q' (Icc 0 T)
  represents : ∀ t ∈ Icc 0 T, ⇑(q t) =ᵐ[intervalMeasure L] field t

def RegularSourceData.zero (L T : ℝ) : RegularSourceData L T 0 0 where
  field _ _ := 0
  cont := continuous_const
  time t _ := (hasDerivAt_const t 0).hasDerivWithinAt
  contRate := continuousOn_const
  represents _ _ := Lp.coeFn_zero ..

def RegularSourceData.tensor {L T : ℝ} (a : SmoothInput T) (v : IntervalL2 L)
    (p : ℝ → ℝ) (hp : Continuous p) (he : ⇑v =ᵐ[intervalMeasure L] p) :
    RegularSourceData L T (fun t => a t • v) (fun t => testDerivative a t • v) where
  field t x := a t * p x
  cont := (a.contDiff.continuous.comp continuous_fst).mul (hp.comp continuous_snd)
  time t _ := ((a.contDiff.differentiable (by simp) t).hasDerivAt.smul_const v).hasDerivWithinAt
  contRate := ((testDerivative a).contDiff.continuous.smul continuous_const).continuousOn
  represents t _ := (Lp.coeFn_smul _ _).trans (he.const_smul _)

def RegularSourceData.add {L T : ℝ} {p p' q q' : ℝ → IntervalL2 L}
    (A : RegularSourceData L T p p') (B : RegularSourceData L T q q') :
    RegularSourceData L T (p+q) (p'+q') where
  field t x := A.field t x+B.field t x
  cont := A.cont.add B.cont
  time t ht := (A.time t ht).add (B.time t ht)
  contRate := A.contRate.add B.contRate
  represents t ht := (Lp.coeFn_add ..).trans ((A.represents t ht).add (B.represents t ht))

def boundarySourceData {L T : ℝ} (g : SmoothInput T) :=
  (RegularSourceData.tensor (testDerivative g) (-(shapeState L)) (fun x => -neumannShape L x)
    (by unfold neumannShape; fun_prop) ((Lp.coeFn_neg _).trans (shapeState_ae L).neg)).add
  (RegularSourceData.tensor g (-(slopeState L)) (fun x => -neumannSlope L x)
    (by unfold neumannSlope; fun_prop) ((Lp.coeFn_neg _).trans (slopeState_ae L).neg))

end KdV
