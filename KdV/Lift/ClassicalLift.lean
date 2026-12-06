module
public import KdV.Lift.SpatialFamily
public import KdV.Lift.TerminalData
public import KdV.Lift.ClassicalJets
public import KdV.Lift.Defect

@[expose] public section
namespace KdV.Lift

open Set

/-- Finite classical jets of the KdV source. The equation and the Dirichlet
conditions are only required on the physical cylinder. -/
structure ClassicalSource (L T : ℝ) where
  y : ℝ → ℝ → ℝ
  yt : ℝ → ℝ → ℝ
  y₁ : ℝ → ℝ → ℝ
  y₂ : ℝ → ℝ → ℝ
  y₃ : ℝ → ℝ → ℝ
  contY : Continuous (Function.uncurry y)
  contT : Continuous (Function.uncurry yt)
  contX : Continuous (Function.uncurry y₁)
  contXX : Continuous (Function.uncurry y₂)
  time : ∀ t x, HasDerivAt (fun s => y s x) (yt t x) t
  space : ∀ t x, x ∈ Icc 0 L → HasDerivAt (y t) (y₁ t x) x ∧
    HasDerivAt (y₁ t) (y₂ t x) x ∧ HasDerivAt (y₂ t) (y₃ t x) x
  left : ∀ t ∈ Icc 0 T, y t 0 = 0
  kdv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, yt t x + y₁ t x + y₃ t x + y t x*y₁ t x = 0

private theorem joint_extension {L : ℝ} (hL : 0 ≤ L) (U : ℝ → Profile L (ℝ×ℝ))
    (hU : Continuous U) : Continuous (fun p : ℝ×ℝ => extendProfile hL (U p.1) p.2) :=
  continuous_eval.comp ((hU.comp continuous_fst).prodMk
    ((show Continuous (projIcc 0 L hL) from continuous_projIcc).comp continuous_snd))

/-- Backward Lax lift on the whole physical rectangle. Both equations,
the smooth spatial jets and zero terminal left Cauchy data follow from the
classical KdV source, with no lift existence assumption. -/
theorem classical_lift_exists {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (Y : ClassicalSource L T) :
    ∃ Z : Moment.ClassicalField L,
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L,
        Z.dt t x + Z.dx t x + Z.dxxx t x = -(Y.y t x * Z.dx t x / 2)) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Z.dxx t x = (1-Z.val t x/6)*Y.y t x) ∧
      Z.val T 0 = 0 ∧ Z.dx T 0 = 0 := by
  let ℓ : Icc 0 L := ⟨0,le_rfl,hL.le⟩
  have cyl (x : ℝ) (hx : x ∈ uIcc 0 L) : x ∈ Icc 0 L := uIcc_of_le hL.le ▸ hx
  have left₁ : Continuous (fun t => Y.y₁ t 0) := Y.contX.comp (continuous_id.prodMk continuous_const)
  have left₂ : Continuous (fun t => Y.y₂ t 0) := Y.contXX.comp (continuous_id.prodMk continuous_const)
  obtain ⟨p,hp,hpT,dp⟩ := c1_terminal_data hT _ _ left₁.continuousOn left₂.continuousOn
  obtain ⟨U,W,hU,hW,hdt,h₀,hx⟩ := spatial_lax_family hL.le Y.y Y.yt Y.contY Y.contT Y.time p hp
  let z := fun t x => (extendProfile hL.le (U t) x).1
  let v := fun t x => (extendProfile hL.le (U t) x).2
  let u := fun t x => (extendProfile hL.le (W t) x).1
  let w := fun t x => (extendProfile hL.le (W t) x).2
  let a := fun t x => (1-z t x/6)*Y.y t x
  let b := fun t x => (1-z t x/6)*Y.y₁ t x-v t x*Y.y t x/6
  let c := fun t x => (1-z t x/6)*Y.yt t x-u t x*Y.y t x/6
  have hzC : Continuous (Function.uncurry z) := (joint_extension _ _ hU.continuous).fst
  have hvC : Continuous (Function.uncurry v) := (joint_extension _ _ hU.continuous).snd
  have huC : Continuous (Function.uncurry u) := (joint_extension _ _ hW).fst
  have haC : Continuous (Function.uncurry a) :=
    (continuous_const.sub (hzC.div_const _)).mul Y.contY
  have hbC : Continuous (Function.uncurry b) :=
    ((continuous_const.sub (hzC.div_const _)).mul Y.contX).sub ((hvC.mul Y.contY).div_const _)
  have dzTime (t x : ℝ) : HasDerivAt (fun s => z s x) (u t x) t := by
    let π := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ (projIcc 0 L hL.le x))
    exact π.hasFDerivAt.comp_hasDerivAt t (hdt t)
  have space (t x : ℝ) (hm : x ∈ Icc 0 L) :
      HasDerivWithinAt (z t) (v t x) (Icc 0 L) x ∧
      HasDerivWithinAt (v t) (a t x) (Icc 0 L) x ∧
      HasDerivWithinAt (u t) (w t x) (Icc 0 L) x ∧
      HasDerivWithinAt (w t) (c t x) (Icc 0 L) x := by
    let x' : Icc 0 L := ⟨x,hm⟩
    have h := hx t x'
    have et (P : Profile L (ℝ×ℝ)) : extendProfile hL.le P x = P x' := by
      simp [extendProfile,projIcc_of_mem hL.le hm,x']
    simp only [z,v,u,w,a,c,et]
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x h.1,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x h.1,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x h.2,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x h.2⟩
  have zJets (t x : ℝ) (hm : x ∈ Icc 0 L) :
      HasDerivWithinAt (z t) (v t x) (Icc 0 L) x ∧
      HasDerivWithinAt (v t) (a t x) (Icc 0 L) x ∧
      HasDerivWithinAt (a t) (b t x) (Icc 0 L) x := by
    obtain ⟨hz,hv,_⟩ := space t x hm
    refine ⟨hz,hv,?_⟩
    dsimp [a,b]
    convert (((hasDerivWithinAt_const x _ (1:ℝ)).sub (hz.div_const 6)).mul
      (Y.space t x hm).1.hasDerivWithinAt) using 1
    simp only [Pi.sub_apply]
    ring
  let Z := classicalFieldFromJets hL z v a b u hzC hvC haC hbC huC
    (fun t x _ => dzTime t x) zJets
  have atZ (t x : ℝ) (hm : x ∈ Icc 0 L) : Z.val t x = z t x ∧ Z.dx t x = v t x ∧
      Z.dxx t x = a t x ∧ Z.dxxx t x = b t x := by
    exact ⟨tangentExtend_eq _ _ _ hm,tangentExtend_eq _ _ _ hm,tangentExtend_eq _ _ _ hm,rfl⟩
  have leftU (t) : (z t 0,v t 0) = p t ∧ (u t 0,w t 0) = deriv p t := by
    have h := h₀ t
    simpa [z,v,u,w,extendProfile,projIcc_of_mem hL.le ℓ.2] using h
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro t ht
    let uₑ := tangentExtend hL.le (u t) (w t)
    let wₑ := tangentExtend hL.le (w t) (c t)
    have hdu (x) (hm : x ∈ Icc 0 L) :
        HasDerivAt uₑ (wₑ x) x ∧ HasDerivAt wₑ (c t x) x := by
      change HasDerivAt uₑ (tangentExtend _ _ _ x) x ∧ _
      rw [tangentExtend_eq _ _ _ hm]
      exact ⟨tangentExtend_derivative hL _ _ hm (space t x hm).2.2.1,
        tangentExtend_derivative hL _ _ hm (space t x hm).2.2.2⟩
    have hdz (x) (hm : x ∈ Icc 0 L) := Z.space t x (uIcc_of_le hL.le ▸ hm)
    have traces := (dp t ht).deriv
    have l := leftU t
    rw [← l.1,← l.2] at traces
    have hdata := zero_left_cauchy (u t 0) (w t 0) (z t 0) (v t 0) (Y.y₁ t 0) (Y.y₂ t 0)
      (congrArg Prod.fst traces) (congrArg Prod.snd traces)
    have ed := atZ t 0 ℓ.2
    have ul : uₑ 0 = u t 0 := tangentExtend_eq _ _ _ ℓ.2
    have wl : wₑ 0 = w t 0 := tangentExtend_eq _ _ _ ℓ.2
    have res := defect_vanishes (L := L) (Y.space t) hdz hdu (fun x hm => by
      obtain ⟨e,ev,ea,eb⟩ := atZ t x hm
      rw [e,ev,ea,eb]
      exact ⟨rfl,rfl⟩) (fun x hm => by
      rw [(atZ t x hm).1,show uₑ x = u t x from tangentExtend_eq _ _ _ hm]) (Y.kdv t ht) (by
      simpa [defect,ul,ed.1,ed.2.1,Y.left t ht] using hdata.1) (by
      simpa [defectX,wl,ed.1,ed.2.1,ed.2.2.1,a,Y.left t ht] using hdata.2)
    intro x hm
    obtain ⟨e,ev,_,eb⟩ := atZ t x (cyl x hm)
    have hr := res x (cyl x hm)
    rw [defect,show uₑ x = u t x from tangentExtend_eq _ _ _ (cyl x hm),e,ev] at hr
    rw [ev,eb]
    exact airylift_of_lax (u t x) _ _ _ _ _ rfl hr
  · intro t _ x hx'
    obtain ⟨e,_,ea,_⟩ := atZ t x (cyl x hx')
    rw [e,ea]
  · rw [(atZ T 0 ℓ.2).1]
    exact congrArg Prod.fst ((leftU T).1.trans hpT)
  · rw [(atZ T 0 ℓ.2).2.1]
    exact congrArg Prod.snd ((leftU T).1.trans hpT)

end KdV.Lift
