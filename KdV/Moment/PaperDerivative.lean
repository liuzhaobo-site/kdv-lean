module
public import KdV.Moment.Balance
public import KdV.Moment.Green
public import KdV.Moment.Weight
public import KdV.Lift.Nonlinear

@[expose] public section

/-! The actual J'(t) of the paper under classical derivative hypotheses.
Spatial equations are imposed only on [0,L] at the selected time.
Global derivative witnesses in time describe smooth extensions. -/
namespace KdV.Moment

open Set MeasureTheory

/-- Derivative witnesses for a classical field on a spatial segment. -/
structure ClassicalField (L : ℝ) where
  val : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dxxx : ℝ → ℝ → ℝ
  time : ∀ t x, x ∈ uIcc 0 L → HasDerivAt (fun s => val s x) (dt t x) t
  space : ∀ t x, x ∈ uIcc 0 L → HasDerivAt (val t) (dx t x) x ∧
    HasDerivAt (dx t) (dxx t x) x ∧ HasDerivAt (dxx t) (dxxx t x) x
  cont : Continuous (Function.uncurry val)
  contT : Continuous (Function.uncurry dt)
  contX : ∀ t, Continuous (dx t)
  contXXX : ∀ t, Continuous (dxxx t)

noncomputable def paperDensity {L : ℝ} (Z H : ClassicalField L) (t x : ℝ) : ℝ :=
  KdV.Lift.lifted (Z.val t x) * H.val t x - weight L t x * (Z.val t x)^2

noncomputable def boundary (L t x z v h : ℝ) : ℝ :=
  weight L t x*z^2 - 2*(1/L)*z*v - (h + weight L t x)*v^2

/-- H represents Θₓₓ. The endpoint trace hypotheses involve H,Hₓ,Hₓₓ
and Zₓₓ, exactly the orders used in the boundary brackets. -/
theorem paper_moment_derivative {L t : ℝ} (Z H : ClassicalField L) (y : ℝ → ℝ)
    (hy : Continuous y)
    (hZ : ∀ x ∈ uIcc 0 L, Z.dt t x + Z.dx t x + Z.dxxx t x = -(y x*Z.dx t x/2))
    (hZ₂ : ∀ x ∈ uIcc 0 L, Z.dxx t x = (1 - Z.val t x/6)*y x)
    (hH : ∀ x ∈ uIcc 0 L, H.dt t x + H.dx t x + H.dxxx t x = 0)
    (hEnds : ∀ e, e = 0 ∨ e = L → Z.dxx t e = 0 ∧ H.dx t e = 0 ∧ H.dxx t e = -H.val t e) :
    HasDerivAt (fun s => ∫ x in 0..L, paperDensity Z H s x)
      ((∫ x in 0..L, 3*(1/L)*((Z.val t x)^2+(Z.dx t x)^2)) +
       (boundary L t L (Z.val t L) (Z.dx t L) (H.val t L) -
        boundary L t 0 (Z.val t 0) (Z.dx t 0) (H.val t 0)) +
       ∫ x in 0..L, (weight L t x-H.val t x)*Z.val t x*y x*Z.dx t x) t := by
  let k := 1/L
  let z := Z.val t
  let v := Z.dx t
  let w := weight L t
  let h := H.val t
  let f := fun x => KdV.Lift.lifted (z x)
  let f₁ := fun x => (6+z x)*v x
  let f₂ := fun x => (6+z x)*Z.dxx t x+(v x)^2
  let f₃ := fun x => (6+z x)*Z.dxxx t x+3*v x*Z.dxx t x
  let flux := weightedFlux k w z v (Z.dxx t) - greenFlux f f₁ f₂ h (H.dx t) (H.dxx t)
  let flux₁ := fun x => (k*(z x)^2+2*w x*z x*v x+2*w x*z x*Z.dxxx t x-3*k*(v x)^2) -
    ((f₁ x+f₃ x)*h x + f x*(H.dx t x+H.dxxx t x))
  let bulk := fun x => 3*k*((z x)^2+(v x)^2)
  let err := fun x => (w x-h x)*z x*y x*v x
  let rate := fun s x => ((6+Z.val s x)*Z.dt s x)*H.val s x +
    KdV.Lift.lifted (Z.val s x)*H.dt s x -
    (-4*k*(Z.val s x)^2 + 2*weight L s x*Z.val s x*Z.dt s x)
  have hs (x) (hx : x ∈ uIcc 0 L) : HasDerivAt flux (flux₁ x) x := by
    obtain ⟨hz, hv, h₂⟩ := Z.space t x hx
    obtain ⟨hh, h₁, hh₂⟩ := H.space t x hx
    exact (weightedFlux_derivative (weight_x L t x) hz hv h₂).sub
      (greenFlux_derivative (KdV.Lift.lifted_derivative hz)
        (KdV.Lift.lifted_second hz hv) (KdV.Lift.lifted_third hz hv h₂) hh h₁ hh₂)
  have hzC : Continuous (fun p : ℝ × ℝ => Z.val p.1 p.2) := Z.cont
  have hztC : Continuous (fun p : ℝ × ℝ => Z.dt p.1 p.2) := Z.contT
  have hhC : Continuous (fun p : ℝ × ℝ => H.val p.1 p.2) := H.cont
  have hhtC : Continuous (fun p : ℝ × ℝ => H.dt p.1 p.2) := H.contT
  have hzSlice (s : ℝ) : Continuous (Z.val s) := hzC.comp (continuous_const.prodMk continuous_id)
  have hhSlice (s : ℝ) : Continuous (H.val s) := hhC.comp (continuous_const.prodMk continuous_id)
  have ht := integral_time_derivative 0 L t (paperDensity Z H) rate (by
    intro s
    change Continuous (fun x => (6 * Z.val s x + (Z.val s x)^2 / 2) * H.val s x -
      ((x-4*s)/L-2/3) * (Z.val s x)^2)
    fun_prop) (by
    change Continuous (fun p : ℝ × ℝ => rate p.1 p.2)
    dsimp [rate, KdV.Lift.lifted, weight]
    fun_prop) (by
    intro x hx s
    have hz := Z.time s x hx
    have hh := H.time s x hx
    have hf := (KdV.Lift.lifted_derivative hz).mul hh
    have hw := (weight_t L s x).mul (hz.mul hz)
    unfold paperDensity
    simp only [pow_two]
    convert hf.sub hw using 1
    dsimp [rate, k]
    ring)
  have hrate (x) (hx : x ∈ uIcc 0 L) : rate t x = bulk x + flux₁ x + err x := by
    apply moment_rate
    · exact KdV.Lift.nonlinear_identity _ _ _ _ _ _ (hZ x hx) (hZ₂ x hx)
    · exact hH x hx
    · exact hZ x hx
  have hev (e : ℝ) (he : e = 0 ∨ e = L) :
      flux e = boundary L t e (z e) (v e) (h e) := by
    obtain ⟨ez, eh, eh₂⟩ := hEnds e he
    have ef : f₂ e = (v e)^2 := by simp [f₂, ez]
    change weightedFlux k w z v (Z.dxx t) e - greenFlux f f₁ f₂ h (H.dx t) (H.dxx t) e = _
    rw [weightedFlux_endpoint _ _ _ _ _ _ ez, greenFlux_endpoint _ _ _ _ _ _ _ _ eh eh₂ ef]
    unfold boundary
    dsimp [k,w]
    ring
  have hvC := Z.contX t
  have hh₁C := H.contX t
  have h₃C := H.contXXX t
  have hz₃C := Z.contXXX t
  have hz₂C : ContinuousOn (Z.dxx t) (uIcc 0 L) :=
    fun x hx => (Z.space t x hx).2.2.continuousAt.continuousWithinAt
  have hb : Continuous bulk := by dsimp [bulk,z,v]; fun_prop
  have he : Continuous err := by dsimp [err,w,h,z,v,weight]; fun_prop
  have hf : ContinuousOn flux₁ (uIcc 0 L) := by
    dsimp [flux₁,f,f₁,f₃,w,z,v,h,weight,KdV.Lift.lifted]
    fun_prop
  have result := integral_balance 0 L t (paperDensity Z H) rate bulk flux flux₁ err ht hs
    (hb.intervalIntegrable _ _) hf.intervalIntegrable (he.intervalIntegrable _ _) hrate
  rw [hev L (Or.inr rfl), hev 0 (Or.inl rfl)] at result
  exact result

end KdV.Moment
