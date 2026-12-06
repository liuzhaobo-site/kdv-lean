module
public import KdV.Control.EnergyTimeRegularity
public import KdV.Control.NeumannLifting
public import KdV.Control.SpaceTimeProduct

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- Two strong time derivatives of the L² state and H¹-compatible initial
values for the first two levels. All three trajectories have energy regularity. -/
structure SecondEnergyJet {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) where
  y : EnergyBanach hL hT
  v : EnergyBanach hL hT
  a : EnergyBanach hL hT
  p₀ : IntervalL2 L
  r₀ : IntervalL2 L
  initial : DirichletSlice L (energyCurve y 0) p₀
  initialVel : DirichletSlice L (energyCurve v 0) r₀
  time : ∀ t ∈ Icc 0 T, HasDerivWithinAt (energyCurve y) (energyCurve v t) (Icc 0 T) t
  timeVel : ∀ t ∈ Icc 0 T, HasDerivWithinAt (energyCurve v) (energyCurve a t) (Icc 0 T) t

namespace SecondEnergyJet
variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}

def p (U : SecondEnergyJet hL hT) := timeIntegratedGradient U.v U.p₀
def r (U : SecondEnergyJet hL hT) := timeIntegratedGradient U.a U.r₀

theorem p_cont (U : SecondEnergyJet hL hT) : ContinuousOn U.p (Icc 0 T) :=
  timeIntegratedGradient_cont _ _

theorem r_cont (U : SecondEnergyJet hL hT) : ContinuousOn U.r (Icc 0 T) :=
  timeIntegratedGradient_cont _ _

theorem p_slice (U : SecondEnergyJet hL hT) (h : 0 < L) :
    (∀ t ∈ Icc 0 T, DirichletSlice L (energyCurve U.y t) (U.p t)) ∧
    ⇑U.y.val.2 =ᵐ[intervalMeasure T] U.p := energy_time_slice h hT _ _ _ U.initial U.time

theorem r_slice (U : SecondEnergyJet hL hT) (h : 0 < L) :
    (∀ t ∈ Icc 0 T, DirichletSlice L (energyCurve U.v t) (U.r t)) ∧
    ⇑U.v.val.2 =ᵐ[intervalMeasure T] U.r := energy_time_slice h hT _ _ _ U.initialVel U.timeVel

theorem p_time (U : SecondEnergyJet hL hT) (h : 0 < L) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt U.p (U.r t) (Icc 0 T) t :=
  integratedGradient_derivative U.v U.p₀ U.r U.r_cont (U.r_slice h).2

def val (U : SecondEnergyJet hL hT) (t : ℝ) :=
  flattenProfile hL (sobolevProfile hL (energyCurve U.y t,U.p t))

def vel (U : SecondEnergyJet hL hT) (t : ℝ) :=
  flattenProfile hL (sobolevProfile hL (energyCurve U.v t,U.r t))

theorem val_cont (U : SecondEnergyJet hL hT) :
    ContinuousOn (Function.uncurry U.val) (Icc 0 T ×ˢ Icc 0 L) :=
  sobolevProfile_joint (T := T) hL (energyCurve U.y) U.p (energyCurve_continuous _).continuousOn U.p_cont

theorem vel_cont (U : SecondEnergyJet hL hT) :
    ContinuousOn (Function.uncurry U.vel) (Icc 0 T ×ˢ Icc 0 L) :=
  sobolevProfile_joint (T := T) hL (energyCurve U.v) U.r (energyCurve_continuous _).continuousOn U.r_cont

theorem val_ae (U : SecondEnergyJet hL hT) (h : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(energyCurve U.y t) =ᵐ[intervalMeasure L] U.val t :=
  sobolevProfile_ae h _ _ (((U.p_slice h).1 t ht).weak h)

theorem vel_ae (U : SecondEnergyJet hL hT) (h : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(energyCurve U.v t) =ᵐ[intervalMeasure L] U.vel t :=
  sobolevProfile_ae h _ _ (((U.r_slice h).1 t ht).weak h)

theorem val_time (U : SecondEnergyJet hL hT) (h : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => U.val s x) (U.vel t x) (Icc 0 T) t :=
  sobolevProfile_time hL (energyCurve U.y) U.p _ _ (U.time t ht) (U.p_time h t ht) x

/-- For v = y − g b, the homogeneous graph equation is A v = −y_t − y y_x − g b'. -/
def ellipticRhs (U : SecondEnergyJet hL hT) (g : ℝ → ℝ) (t : ℝ) : IntervalL2 L :=
  -(energyCurve U.v t) - spatialProductCLM hL (U.p t) (U.p t) - g t • slopeState L

theorem ellipticRhs_cont (U : SecondEnergyJet hL hT) (g : ℝ → ℝ) (cg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (U.ellipticRhs g) (Icc 0 T) :=
  ((energyCurve_continuous U.v).continuousOn.neg.sub
    (((spatialProductCLM hL).continuous.comp_continuousOn U.p_cont).clm_apply U.p_cont)).sub
    (cg.smul continuousOn_const)

def ControlledGraph (U : SecondEnergyJet hL hT) (g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, OperatorGraph L (energyCurve U.y t - g t • shapeState L) (U.ellipticRhs g t)

end SecondEnergyJet
end KdV
