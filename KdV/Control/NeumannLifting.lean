module

public import KdV.Control.RegularLinearOrbit
@[expose] public section
noncomputable section
open Set MeasureTheory

namespace KdV

/-- Homogenizing the right derivative requires one spatial polynomial. -/
def neumannShape (L x : ℝ) := x*(x-L)/L
def neumannSlope (L x : ℝ) := (2*x-L)/L

theorem neumannShape_traces {L : ℝ} (hL : 0 < L) :
    neumannShape L 0 = 0 ∧ neumannShape L L = 0 ∧ neumannSlope L L = 1 := by
  simp [neumannShape,neumannSlope,hL.ne',show 2*L-L=L by ring]

theorem neumannShape_jets (L x : ℝ) :
    HasDerivAt (neumannShape L) (neumannSlope L x) x ∧
    HasDerivAt (neumannSlope L) (2/L) x ∧ HasDerivAt (fun _ : ℝ => 2/L) 0 x := by
  refine ⟨?_,?_,hasDerivAt_const _ _⟩
  · change HasDerivAt (fun s : ℝ => s*(s-L)/L) ((2*x-L)/L) x
    rw [show (2*x-L)/L = (1*(x-L)+x*1)/L by ring]
    exact (((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const L)).div_const L)
  · change HasDerivAt (fun s : ℝ => (2*s-L)/L) (2/L) x
    simpa using ((((hasDerivAt_id x).const_mul 2).sub_const L).div_const L)

def shapeState (L : ℝ) : IntervalL2 L :=
  (continuous_memLp_segment (T := L) (f := neumannShape L) (by unfold neumannShape; fun_prop)).toLp
def slopeState (L : ℝ) : IntervalL2 L :=
  (continuous_memLp_segment (T := L) (f := neumannSlope L) (by unfold neumannSlope; fun_prop)).toLp

theorem shapeState_ae (L : ℝ) : ⇑(shapeState L) =ᵐ[intervalMeasure L] neumannShape L :=
  MemLp.coeFn_toLp _
theorem slopeState_ae (L : ℝ) : ⇑(slopeState L) =ᵐ[intervalMeasure L] neumannSlope L :=
  MemLp.coeFn_toLp _

/-- Strong orbit for the homogeneous-trace correction accompanying g(t)b(x).
Its forcing equals −g′b−gDb and its initial state vanishes. -/
def ShiftFamily.boundaryCorrection {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (g : SmoothInput T) := (R.forcingOrbit hc hT (testDerivative g) (-(shapeState L))).add
      (by obtain ⟨k,l,hk,_,_,rfl⟩ := hc; exact Spectrum.length_pos hk)
      (R.forcingOrbit hc hT g (-(slopeState L)))

theorem ShiftFamily.boundaryCorrection_initial {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (g : SmoothInput T) : (R.boundaryCorrection hc hT g).val 0 = 0 := by
  change R.forcedOrbit hT _ _ 0 + R.forcedOrbit hT _ _ 0 = 0
  rw [R.forcedOrbit_initial,R.forcedOrbit_initial,add_zero]

theorem neumann_lift_cancellation {L T : ℝ} (g : SmoothInput T) (t x : ℝ) :
    (testDerivative g t * (-neumannShape L x) + g t * (-neumannSlope L x)) +
      testDerivative g t * neumannShape L x + g t * neumannSlope L x = 0 := by ring

/-- Restore the imposed derivative at the right endpoint after solving the
homogeneous-trace correction problem. -/
def addNeumannLift {L T : ℝ} (g : SmoothInput T) (Y : Moment.ClassicalField L) : Moment.ClassicalField L where
  val t x := Y.val t x + g t * neumannShape L x
  dt t x := Y.dt t x + testDerivative g t * neumannShape L x
  dx t x := Y.dx t x + g t * neumannSlope L x
  dxx t x := Y.dxx t x + g t * (2/L)
  dxxx := Y.dxxx
  time t x hx := (Y.time t x hx).add (((g.contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
  space t x hx := by
    obtain ⟨Y₁,Y₂,Y₃⟩ := Y.space t x hx
    obtain ⟨b₁,b₂,_⟩ := neumannShape_jets L x
    exact ⟨Y₁.add (b₁.const_mul _),Y₂.add (b₂.const_mul _),Y₃.add_const _⟩
  cont := Y.cont.add ((g.contDiff.continuous.comp continuous_fst).mul
    ((show Continuous (neumannShape L) by unfold neumannShape; fun_prop).comp continuous_snd))
  contT := Y.contT.add (((testDerivative g).contDiff.continuous.comp continuous_fst).mul
    ((show Continuous (neumannShape L) by unfold neumannShape; fun_prop).comp continuous_snd))
  contX t := (Y.contX t).add (continuous_const.mul (by unfold neumannSlope; fun_prop))
  contXXX := Y.contXXX

theorem addNeumannLift_recovers {L T : ℝ} (hL : 0 < L) (g : SmoothInput T)
    (Y : Moment.ClassicalField L) (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x =
      testDerivative g t * (-neumannShape L x) + g t * (-neumannSlope L x))
    (bd : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0 ∧ Y.dx t L = 0) :
    let Z := addNeumannLift g Y
    Continuous (Function.uncurry Z.dx) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Z.dt t x + Z.dx t x + Z.dxxx t x = 0) ∧
    (∀ t ∈ Icc 0 T, Z.val t 0 = 0 ∧ Z.val t L = 0 ∧ Z.dx t L = g t) ∧ Z.val 0 = Y.val 0 := by
  obtain ⟨b₀,bL,b'⟩ := neumannShape_traces hL
  refine ⟨hx.add ((g.contDiff.continuous.comp continuous_fst).mul
    ((show Continuous (neumannSlope L) by unfold neumannSlope; fun_prop).comp continuous_snd)),?_,?_,?_⟩
  · intro t ht x hm
    dsimp [addNeumannLift]
    linarith [eqn t ht x hm,neumann_lift_cancellation (L := L) g t x]
  · intro t ht
    obtain ⟨y₀,yL,y'⟩ := bd t ht
    simp [addNeumannLift,y₀,yL,y',b₀,bL,b']
  · funext x
    have h₀ : g 0 = 0 := (test_iterate_boundary g 0).1
    simp [addNeumannLift,h₀]

end KdV
