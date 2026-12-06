module
public import KdV.Operator.GreenDerivatives
public import KdV.Control.RegularLinearOrbit
public import KdV.Lift.CylinderExtension

@[expose] public section
noncomputable section
namespace KdV
open MeasureTheory Set

theorem derivativeWithin_of_weak_continuous {L : ℝ} (hL : 0 < L) {a b : ℝ → ℝ}
    (ca : Continuous a) (cb : Continuous b) (h : HasIntervalWeakDeriv L a b) :
    ∀ x ∈ Icc 0 L, HasDerivWithinAt a (b x) (Icc 0 L) x := by
  intro x hx
  have d := intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 x)
    cb.stronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
  apply ((d.const_add (a 0)).hasDerivWithinAt).congr_of_mem _ hx
  intro ξ hξ
  have he := weakDeriv_trace_fundamental hL ca.continuousOn (continuousOn_interval_memLp cb.continuousOn) h ξ hξ
  linarith

private def extendLinearJets {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u ux uxx uxxx ut : ℝ → ℝ → ℝ)
    (c₀ : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 L))
    (c₁ : ContinuousOn (Function.uncurry ux) (Icc 0 T ×ˢ Icc 0 L))
    (c₃ : ContinuousOn (Function.uncurry uxxx) (Icc 0 T ×ˢ Icc 0 L))
    (cₜ : ContinuousOn (Function.uncurry ut) (Icc 0 T ×ˢ Icc 0 L))
    (dₜ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (d₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (u t) (ux t x) (Icc 0 L) x)
    (d₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (ux t) (uxx t x) (Icc 0 L) x)
    (d₃ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (uxx t) (uxxx t x) (Icc 0 L) x) :
    Moment.ClassicalField L where
  val := Lift.rectExtend L T u
  dx := Lift.rectExtend L T ux
  dxx := Lift.rectExtend L T uxx
  dxxx := Lift.rectExtend L T uxxx
  dt := Lift.rectTimeRate L T ut
  time t x _ := Lift.rectExtend_time hL hT _ _ dₜ t x
  space t x hx := by
    rw [uIcc_of_le hL.le] at hx
    exact ⟨Lift.rectExtend_space hL hT _ _ d₁ t x hx,Lift.rectExtend_space hL hT _ _ d₂ t x hx,
      Lift.rectExtend_space hL hT _ _ d₃ t x hx⟩
  cont := Lift.rectExtend_continuous hL hT _ c₀
  contT := Lift.rectTimeRate_continuous hL hT _ cₜ
  contX t := (Lift.rectExtend_continuous hL hT _ c₁).comp (continuous_const.prodMk continuous_id)
  contXXX t := (Lift.rectExtend_continuous hL hT _ c₃).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1200000 in
/-- Realize a twice time-strong KdV orbit as a classical scalar field,
with its true data, all homogeneous boundary traces and its specified forcing. -/
theorem RegularLinearOrbit.classicalField_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (R : ShiftFamily L) {q q' : ℝ → IntervalL2 L} (U : RegularLinearOrbit L T q q')
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hrep : ∀ t ∈ Icc 0 T, ⇑(q t) =ᵐ[intervalMeasure L] f t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t)
    (cq : ContinuousOn q' (Icc 0 T)) :
    ∃ Y : Moment.ClassicalField L, Continuous (Function.uncurry Y.dx) ∧
      (∀ t ∈ Icc 0 T, ⇑(U.val t) =ᵐ[intervalMeasure L] Y.val t) ∧
      (∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0 ∧ Y.dx t L = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x) := by
  obtain ⟨J⟩ := greenDerivatives_exist hL R.G (fun x => (R.graph _ _).mpr rfl)
  let A := q - U.vel
  let B := q' - U.acc
  have dA (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt A (B t) (Icc 0 T) t := (dq t ht).sub (U.timeVel t ht)
  have cA : ContinuousOn A (Icc 0 T) := fun t ht => (dA t ht).continuousWithinAt
  have cB : ContinuousOn B (Icc 0 T) := cq.sub U.contAcc
  let F (a b : IntervalL2 L) := flattenProfile hL.le (sobolevProfile hL.le (a,b))
  let V := fun t => F (R.G (A t)) (J.P (A t))
  let P := fun t => F (J.P (A t)) (J.Q (A t))
  let Q := fun t => F (J.Q (A t)) (J.D (A t))
  let Vt := fun t => F (R.G (B t)) (J.P (B t))
  let D := fun t x => f t x - Vt t x - P t x
  have cF (a b : IntervalL2 L) : Continuous (F a b) :=
    (sobolevProfile hL.le (a,b)).continuous.comp continuous_projIcc
  let S := Icc 0 T ×ˢ Icc 0 L
  have cV : ContinuousOn (Function.uncurry V) S := sobolevProfile_joint (T := T) hL.le (fun t => R.G (A t)) (fun t => J.P (A t))
    (R.G.continuous.comp_continuousOn cA) (J.P.continuous.comp_continuousOn cA)
  have cP : ContinuousOn (Function.uncurry P) S := sobolevProfile_joint (T := T) hL.le (fun t => J.P (A t)) (fun t => J.Q (A t))
    (J.P.continuous.comp_continuousOn cA) (J.Q.continuous.comp_continuousOn cA)
  have cVt : ContinuousOn (Function.uncurry Vt) S := sobolevProfile_joint (T := T) hL.le (fun t => R.G (B t)) (fun t => J.P (B t))
    (R.G.continuous.comp_continuousOn cB) (J.P.continuous.comp_continuousOn cB)
  have cD : ContinuousOn (Function.uncurry D) S := (hf.continuousOn.sub cVt).sub cP
  have dVt (t) (ht : t ∈ Icc 0 T) (x : ℝ) (_ : x ∈ Icc 0 L) :
      HasDerivWithinAt (fun s => V s x) (Vt t x) (Icc 0 T) t := by
    apply sobolevProfile_time hL.le (fun t => R.G (A t)) (fun t => J.P (A t)) (R.G (B t)) (J.P (B t))
    · exact R.G.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht)
    · exact J.P.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht)
  have dV (t) (_ : t ∈ Icc 0 T) := sobolevProfile_spatial hL _ _ _ (J.first (A t)) (J.second (A t))
  have dP (t) (_ : t ∈ Icc 0 T) := sobolevProfile_spatial hL _ _ _ (J.second (A t)) (J.third (A t))
  have dQ (t) (ht : t ∈ Icc 0 T) : ∀ x ∈ Icc 0 L, HasDerivWithinAt (Q t) (D t x) (Icc 0 L) x := by
    have hv : ⇑(U.vel t) =ᵐ[intervalMeasure L] Vt t := by
      rw [(R.graph _ _).mp (U.graphVel t ht)]
      exact sobolevProfile_ae hL _ _ (J.first (B t))
    have hp := sobolevProfile_ae hL _ _ (J.second (A t))
    have hD : ⇑(J.D (A t)) =ᵐ[intervalMeasure L] D t := by
      have hs : J.D (A t) = q t - U.vel t - J.P (A t) := by
        rw [eq_sub_iff_add_eq,add_comm]
        exact J.sum _
      rw [hs]
      exact (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans ((hrep t ht).sub hv)).sub hp)
    exact derivativeWithin_of_weak_continuous hL (cF _ _)
      (((hf.comp (continuous_const.prodMk continuous_id)).sub (cF _ _)).sub (cF _ _))
      ((J.third _).congr_ae (sobolevProfile_ae hL _ _ (J.third _)) hD)
  let Y := extendLinearJets hL hT V P Q D Vt cV cP cD cVt dVt dV dP dQ
  refine ⟨Y,Lift.rectExtend_continuous hL hT _ cP,?_,?_,?_⟩
  · intro t ht
    rw [(R.graph _ _).mp (U.graph t ht)]
    apply (sobolevProfile_ae hL _ _ (J.first (A t))).trans
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact (Lift.rectExtend_eq hL hT V ht (Ioo_subset_Icc_self hx)).symm
  · intro t ht
    change Lift.rectExtend L T V t 0 = 0 ∧ Lift.rectExtend L T V t L = 0 ∧ Lift.rectExtend L T P t L = 0
    simpa only [Lift.rectExtend_eq hL hT _ ht (left_mem_Icc.mpr hL.le),
      Lift.rectExtend_eq hL hT _ ht (right_mem_Icc.mpr hL.le)] using J.traces (A t)
  · intro t ht x hx
    rw [uIcc_of_le hL.le] at hx
    change Lift.rectTimeRate L T Vt t x + Lift.rectExtend L T P t x + Lift.rectExtend L T D t x = _
    rw [Lift.rectTimeRate_eq hL hT _ ht hx,Lift.rectExtend_eq hL hT _ ht hx,Lift.rectExtend_eq hL hT _ ht hx]
    dsimp only [D]
    ring

end KdV
