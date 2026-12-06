module
public import KdV.Lift.Extension
public import KdV.Moment.PaperDerivative

@[expose] public section
namespace KdV.Lift

open Set

/-- Three within-segment spatial derivatives suffice for a field with
ordinary derivative witnesses, including at the endpoints. -/
noncomputable def classicalFieldFromJets {L : ℝ} (hL : 0 < L)
    (f v a b u : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hv : Continuous (Function.uncurry v))
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    (hu : Continuous (Function.uncurry u))
    (dt : ∀ t x, x ∈ Icc 0 L → HasDerivAt (fun s => f s x) (u t x) t)
    (dx : ∀ t x, x ∈ Icc 0 L → HasDerivWithinAt (f t) (v t x) (Icc 0 L) x ∧
      HasDerivWithinAt (v t) (a t x) (Icc 0 L) x ∧
      HasDerivWithinAt (a t) (b t x) (Icc 0 L) x) : Moment.ClassicalField L where
  val t := tangentExtend hL.le (f t) (v t)
  dt := u
  dx t := tangentExtend hL.le (v t) (a t)
  dxx t := tangentExtend hL.le (a t) (b t)
  dxxx := b
  time t x hx := by
    rw [uIcc_of_le hL.le] at hx
    simpa only [tangentExtend_eq hL.le _ _ hx] using dt t x hx
  space t x hx := by
    rw [uIcc_of_le hL.le] at hx
    obtain ⟨h₁,h₂,h₃⟩ := dx t x hx
    simp only [tangentExtend_eq hL.le _ _ hx]
    exact ⟨tangentExtend_derivative hL _ _ hx h₁, tangentExtend_derivative hL _ _ hx h₂,
      tangentExtend_derivative hL _ _ hx h₃⟩
  cont := tangentExtend_joint _ f v hf hv
  contT := hu
  contX t := (tangentExtend_joint _ v a hv ha).comp (continuous_const.prodMk continuous_id)
  contXXX t := hb.comp (continuous_const.prodMk continuous_id)

end KdV.Lift
