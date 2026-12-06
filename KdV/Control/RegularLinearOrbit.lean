module

public import KdV.Control.SmoothForcing
public import KdV.Control.ClassicalProfiles
@[expose] public section
noncomputable section
open Set MeasureTheory

namespace KdV

/-- Two time derivatives for a strong solution with homogeneous spatial
traces. Differentiating the PDE once controls the spatial graph of its rate. -/
structure RegularLinearOrbit (L T : ℝ) (q q' : ℝ → IntervalL2 L) where
  val : ℝ → IntervalL2 L
  vel : ℝ → IntervalL2 L
  acc : ℝ → IntervalL2 L
  time : ∀ t ∈ Icc 0 T, HasDerivWithinAt val (vel t) (Icc 0 T) t
  timeVel : ∀ t ∈ Icc 0 T, HasDerivWithinAt vel (acc t) (Icc 0 T) t
  contAcc : ContinuousOn acc (Icc 0 T)
  graph : ∀ t ∈ Icc 0 T, OperatorGraph L (val t) (q t - vel t)
  graphVel : ∀ t ∈ Icc 0 T, OperatorGraph L (vel t) (q' t - acc t)

def RegularLinearOrbit.add {L T : ℝ} (hL : 0 < L) {p p' q q' : ℝ → IntervalL2 L}
    (U : RegularLinearOrbit L T p p') (V : RegularLinearOrbit L T q q') :
    RegularLinearOrbit L T (p+q) (p'+q') where
  val := U.val+V.val
  vel := U.vel+V.vel
  acc := U.acc+V.acc
  time t ht := (U.time t ht).add (V.time t ht)
  timeVel t ht := (U.timeVel t ht).add (V.timeVel t ht)
  contAcc := U.contAcc.add V.contAcc
  graph t ht := by
    simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      operatorGraph_combine hL (U.graph t ht) (V.graph t ht) 1 1
  graphVel t ht := by
    simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      operatorGraph_combine hL (U.graphVel t ht) (V.graphVel t ht) 1 1

theorem ShiftFamily.evolved_graph {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) {x f : IntervalL2 L} (hg : OperatorGraph L x f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => R.homogeneous τ x) (-(R.homogeneous t f)) (Icc 0 T) t ∧
    OperatorGraph L (R.homogeneous t x) (R.homogeneous t f) := by
  rw [(R.graph _ _).mp hg]
  exact ⟨R.homogeneous_derivative hc hT ht f,(R.graph _ _).mpr (R.homogeneous_commute hc ht.1 f)⟩

def ShiftFamily.initialOrbit {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (ψ : SmoothInput L) : RegularLinearOrbit L T 0 0 where
  val t := R.homogeneous t (testState ψ)
  vel t := -(R.homogeneous t (testState (testKdV ψ)))
  acc t := R.homogeneous t (testState (testKdV (testKdV ψ)))
  time _ ht := (R.evolved_graph hc hT (test_in_operatorGraph ψ) ht).1
  timeVel _ ht := by simpa only [Pi.neg_def,neg_neg] using
    (R.evolved_graph hc hT (test_in_operatorGraph (testKdV ψ)) ht).1.neg
  contAcc := R.homogeneous_continuous hc hT _
  graph _ ht := by simpa using (R.evolved_graph hc hT (test_in_operatorGraph ψ) ht).2
  graphVel t ht := by
    have H := (R.evolved_graph hc hT (test_in_operatorGraph (testKdV ψ)) ht).2
    apply (R.graph _ _).mpr
    simpa using congrArg Neg.neg ((R.graph _ _).mp H)

def ShiftFamily.forcingOrbit {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (a : SmoothInput T) (f : IntervalL2 L) :
    RegularLinearOrbit L T (fun t => a t • f) (fun t => testDerivative a t • f) where
  val := R.forcedOrbit hT a f
  vel := R.forcedOrbit hT (testDerivative a) f
  acc := R.forcedOrbit hT (testDerivative (testDerivative a)) f
  time t _ := (R.forcedOrbit_deriv hc hT a f t).hasDerivWithinAt
  timeVel t _ := (R.forcedOrbit_deriv hc hT _ f t).hasDerivWithinAt
  contAcc t _ := (R.forcedOrbit_deriv hc hT _ f t).continuousAt.continuousWithinAt
  graph _ ht := R.forcedOrbit_graph hc hT _ f ht
  graphVel _ ht := R.forcedOrbit_graph hc hT _ f ht

end KdV
