module
public import KdV.Lift.Sensitivity

@[expose] public section
namespace KdV.Lift

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Ordinary spatial IVP together with its differentiated parameter IVP,
in spatial derivative form on the actual closed interval. -/
theorem affine_profile_equations {L : ℝ} (hL : 0 ≤ L)
    (A : ℝ → Profile L (E →L[ℝ] E)) (B : ℝ → Profile L E) (p : ℝ → E)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hp : ContDiff ℝ 1 p) :
    ∃ U W : ℝ → Profile L E, ContDiff ℝ 1 U ∧ Continuous W ∧
      (∀ t, HasDerivAt U (W t) t) ∧
      (∀ t, U t ⟨0,le_rfl,hL⟩ = p t ∧ W t ⟨0,le_rfl,hL⟩ = deriv p t) ∧
      (∀ t (x : Icc 0 L),
        HasDerivWithinAt (extendProfile hL (U t)) (A t x (U t x) + B t x) (Icc 0 L) x ∧
        HasDerivWithinAt (extendProfile hL (W t))
          (deriv A t x (U t x) + A t x (W t x) + deriv B t x) (Icc 0 L) x) := by
  obtain ⟨U,W,hU,hW,dt,eu,ew⟩ := affine_profile_sensitivity hL A B p hA hB hp
  refine ⟨U,W,hU,hW,dt,?_,?_⟩
  · intro t
    let o : Icc (0:ℝ) L := ⟨0,le_rfl,hL⟩
    have hu := congrArg (fun f : Profile L E => f o) (eu t)
    have hw := congrArg (fun f : Profile L E => f o) (ew t)
    change U t o = p t + primitiveCLM hL _ o at hu
    change W t o = deriv p t + primitiveCLM hL _ o at hw
    simpa [o,primitive_zeroval] using And.intro hu hw
  · intro t x
    constructor
    · have hd := (primitive_derivative_within hL (mulProfile (A t) (U t)+ B t) x.2).const_add (p t)
      convert hd using 1
      · funext s
        change U t _ = _
        exact congrArg (fun (f : Profile L E) => f (projIcc 0 L hL s)) (eu t)
      · dsimp [extendProfile]
        rw [projIcc_val]
        rfl
    · have hd := (primitive_derivative_within hL
          (mulProfile (deriv A t) (U t) + mulProfile (A t) (W t) + deriv B t) x.2).const_add
          (deriv p t)
      convert hd using 1
      · funext s
        change W t _ = _
        exact congrArg (fun (f : Profile L E) => f (projIcc 0 L hL s)) (ew t)
      · dsimp [extendProfile]
        rw [projIcc_val]
        rfl

end KdV.Lift
