module

public import KdV.Moment.Balance
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section

open Set MeasureTheory
namespace KdV

/-- Flux for the classical L² energy equation. -/
noncomputable def energyFlux (y v w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(y x)^2 - 2*y x*w x + (v x)^2 - (2/3)*(y x)^3

theorem energyFlux_derivative {y v w : ℝ → ℝ} {x w' yt : ℝ}
    (hy : HasDerivAt y (v x) x) (hv : HasDerivAt v (w x) x) (hw : HasDerivAt w w' x)
    (hpde : yt + v x + w' + y x*v x = 0) :
    HasDerivAt (energyFlux y v w) (2*y x*yt) x := by
  unfold energyFlux
  convert ((((hy.pow 2).neg.sub ((hy.const_mul 2).mul hw)).add (hv.pow 2)).sub
    ((hy.pow 3).const_mul (2/3))) using 1
  linear_combination (2*y x) * hpde

theorem classical_energy_rate {L t : ℝ} (y yt v w w₃ : ℝ → ℝ → ℝ)
    (hy : ∀ s, Continuous (y s))
    (hr : Continuous (fun p : ℝ × ℝ => 2 * y p.1 p.2 * yt p.1 p.2))
    (ht : ∀ x ∈ uIcc 0 L, ∀ s, HasDerivAt (fun τ => y τ x) (yt s x) s)
    (hx : ∀ x ∈ uIcc 0 L, HasDerivAt (y t) (v t x) x ∧
      HasDerivAt (v t) (w t x) x ∧ HasDerivAt (w t) (w₃ t x) x)
    (hpde : ∀ x ∈ uIcc 0 L, yt t x + v t x + w₃ t x + y t x*v t x = 0)
    (h0 : y t 0 = 0) (hL : y t L = 0) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..L, (y s x)^2) ((v t L)^2 - (v t 0)^2) t := by
  let rate := fun s x => 2*y s x*yt s x
  have hder : HasDerivAt (fun s => ∫ x in (0:ℝ)..L, (y s x)^2)
      (∫ x in (0:ℝ)..L, rate t x) t := by
    apply Moment.integral_time_derivative 0 L t (fun s x => (y s x)^2) rate
    · exact fun s => (hy s).pow 2
    · exact hr
    · intro x h s
      convert (ht x h s).pow 2 using 1; simp [rate]
  have hs : Continuous (rate t) := hr.comp (continuous_const.prodMk continuous_id)
  have hflux := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := energyFlux (y t) (v t) (w t)) (f' := rate t) (fun x h =>
      energyFlux_derivative (hx x h).1 (hx x h).2.1 (hx x h).2.2 (hpde x h))
    (hs.intervalIntegrable 0 L)
  simpa [hflux, energyFlux, h0, hL] using hder

end KdV
