module
public import KdV.Operator.SobolevDomain
public import KdV.Control.Primitive
public import KdV.Lift.Profiles

@[expose] public section
noncomputable section
namespace KdV
open MeasureTheory Set

/-- Recover the continuous representative from a function and its weak
derivative. Subtract the mean of the primitive and restore the given mean. -/
def sobolevProfile {L : ℝ} (hL : 0 ≤ L) : (IntervalL2 L × IntervalL2 L) →L[ℝ] OnSegment L ℝ :=
  let a := ContinuousLinearMap.fst ℝ (IntervalL2 L) (IntervalL2 L)
  let b := ContinuousLinearMap.snd ℝ (IntervalL2 L) (IntervalL2 L)
  let mean := (1/L) • (rightTraceCLM hL).comp (a - (primitiveCLM hL).comp b)
  mean.smulRight (1 : OnSegment L ℝ) + (primitiveProfileCLM hL).comp b

private theorem trace_const {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    rightTraceCLM hL (Lp.const 2 (intervalMeasure L) c) = L*c := by
  rw [rightTraceCLM,integralAt_eq,intervalIntegral.integral_of_le hL,integral_Ioc_eq_integral_Ioo]
  change (∫ x, Lp.const 2 (intervalMeasure L) c x ∂intervalMeasure L) = _
  rw [MeasureTheory.integral_congr_ae (Lp.coeFn_const 2 (intervalMeasure L) c)]
  simp [intervalMeasure,hL]

theorem sobolevProfile_ae {L : ℝ} (hL : 0 < L) (a b : IntervalL2 L)
    (hw : HasIntervalWeakDeriv L a b) :
    ⇑a =ᵐ[intervalMeasure L] flattenProfile hL.le (sobolevProfile hL.le (a,b)) := by
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL (Lp.memLp a) (Lp.memLp b)).mp hw
  have heq : a - primitiveCLM hL.le b = Lp.const 2 (intervalMeasure L) c := by
    apply Lp.ext
    filter_upwards [hc,primitiveCLM_ae hL.le b,Lp.coeFn_sub a (primitiveCLM hL.le b),
      Lp.coeFn_const 2 (intervalMeasure L) c] with x ha hb hd hk
    rw [hd,hk]
    change a x - (primitiveCLM _ b) x = c
    rw [hb,ha,weakPrimitive]
    ring
  filter_upwards [hc,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x ha hx
  rw [ha]
  change _ = ((1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b))) * 1 +
    integralAt (projIcc 0 L hL.le x) b
  rw [heq,trace_const hL.le,integralAt_eq,projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)]
  simp [weakPrimitive,hL.ne']

theorem sobolevProfile_spatial {L : ℝ} (hL : 0 < L) (a b c : IntervalL2 L)
    (hab : HasIntervalWeakDeriv L a b) (hbc : HasIntervalWeakDeriv L b c) :
    ∀ x ∈ Icc 0 L, HasDerivWithinAt (flattenProfile hL.le (sobolevProfile hL.le (a,b)))
      (flattenProfile hL.le (sobolevProfile hL.le (b,c)) x) (Icc 0 L) x := by
  let A := flattenProfile hL.le (sobolevProfile hL.le (a,b))
  let B := flattenProfile hL.le (sobolevProfile hL.le (b,c))
  have ca : Continuous A := (sobolevProfile hL.le (a,b)).continuous.comp continuous_projIcc
  have cb : Continuous B := (sobolevProfile hL.le (b,c)).continuous.comp continuous_projIcc
  have H : HasIntervalWeakDeriv L A B := hab.congr_ae (sobolevProfile_ae hL a b hab) (sobolevProfile_ae hL b c hbc)
  intro x hx
  have hI := intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 x)
    cb.stronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
  apply ((hI.const_add (A 0)).hasDerivWithinAt).congr_of_mem _ hx
  intro ξ hξ
  have he := weakDeriv_trace_fundamental hL ca.continuousOn (continuousOn_interval_memLp cb.continuousOn) H ξ hξ
  linarith

theorem sobolevProfile_joint {L T : ℝ} (hL : 0 ≤ L) (a b : ℝ → IntervalL2 L)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    ContinuousOn (fun p : ℝ×ℝ => flattenProfile hL (sobolevProfile hL (a p.1,b p.1)) p.2)
      (Icc 0 T ×ˢ Icc 0 L) := by
  have h := (sobolevProfile hL).continuous.comp_continuousOn (ha.prodMk hb)
  have hp : Continuous (projIcc 0 L hL) := continuous_projIcc
  exact continuous_eval.comp_continuousOn ((h.comp continuousOn_fst (fun _ hp => hp.1)).prodMk
    (hp.comp continuous_snd).continuousOn)

theorem sobolevProfile_time {L T t : ℝ} (hL : 0 ≤ L) (a b : ℝ → IntervalL2 L)
    (a' b' : IntervalL2 L) (ha : HasDerivWithinAt a a' (Icc 0 T) t)
    (hb : HasDerivWithinAt b b' (Icc 0 T) t) (x : ℝ) :
    HasDerivWithinAt (fun s => flattenProfile hL (sobolevProfile hL (a s,b s)) x)
      (flattenProfile hL (sobolevProfile hL (a',b')) x) (Icc 0 T) t := by
  let e := (ContinuousMap.evalCLM ℝ (projIcc 0 L hL x) (M := ℝ)).comp (sobolevProfile hL)
  exact e.hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk hb)

end KdV
