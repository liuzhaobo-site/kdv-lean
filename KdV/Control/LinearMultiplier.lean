module

public import KdV.Moment.PaperDerivative
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public section

open MeasureTheory Set
namespace KdV

/-- Linear KdV multiplier identity with an arbitrary affine spatial weight.
(a,b)=(1,0) gives energy; (a,b)=(0,1) gives the smoothing estimate. -/
theorem linear_multiplier {L t : ℝ} (Y : Moment.ClassicalField L) (a b : ℝ)
    (force : ℝ → ℝ) (hf : Continuous force)
    (hd : ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = force x)
    (hz : Y.val t 0 = 0) (hL : Y.val t L = 0) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..L, (a+b*x)*(Y.val s x)^2)
      ((∫ x in (0:ℝ)..L, b*((Y.val t x)^2-3*(Y.dx t x)^2)) +
        ((a+b*L)*(Y.dx t L)^2 - a*(Y.dx t 0)^2) +
        ∫ x in (0:ℝ)..L, 2*(a+b*x)*Y.val t x*force x) t := by
  let w := fun x : ℝ => a+b*x
  let v := Y.val t
  let g := Y.dx t
  let k := Y.dxxx t
  let bulk := fun x => b*((v x)^2-3*(g x)^2)
  let flux := fun x => -Moment.weightedFlux b w v g (Y.dxx t) x
  let flux' := fun x => -(b*(v x)^2+2*w x*v x*g x+2*w x*v x*k x-3*b*(g x)^2)
  let err := fun x => 2*w x*v x*force x
  let dens := fun s x => w x*(Y.val s x)^2
  let rate := fun s x => 2*w x*Y.val s x*Y.dt s x
  have hv (s : ℝ) : Continuous (Y.val s) := Y.cont.comp (continuous_const.prodMk continuous_id)
  have hw : Continuous w := continuous_const.add (continuous_const.mul continuous_id)
  have hg := Y.contX t
  have hk := Y.contXXX t
  have hder := Moment.integral_time_derivative 0 L t dens rate
    (fun s => hw.mul ((hv s).pow 2))
    (((continuous_const.mul (hw.comp continuous_snd)).mul Y.cont).mul Y.contT) (by
      intro x h s
      convert (((Y.time s x h).pow 2).const_mul (w x)) using 1
      dsimp [rate]; ring)
  have h := Moment.integral_balance 0 L t dens rate bulk flux flux' err hder (by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := Y.space t x hx
    have dw : HasDerivAt w b x := by
      simpa [w] using (((hasDerivAt_id x).const_mul b).const_add a)
    exact (Moment.weightedFlux_derivative dw h1 h2 h3).neg)
    ((continuous_const.mul (((hv t).pow 2).sub (continuous_const.mul (hg.pow 2)))).intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; dsimp [flux',w,v,g,k]; have h' := hv t; fun_prop)
    ((((continuous_const.mul hw).mul (hv t)).mul hf).intervalIntegrable _ _)
    (by intro x hx; dsimp [rate,bulk,flux',err,v,g,k]; linear_combination (2*w x*Y.val t x) * hd x hx)
  simpa [dens,bulk,flux,err,w,v,g,Moment.weightedFlux,hz,hL] using h

end KdV
