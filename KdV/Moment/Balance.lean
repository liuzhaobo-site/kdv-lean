module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! From pointwise time/space balances to a derivative of the actual
interval integral, including differentiation under the integral sign. -/
namespace KdV.Moment

open Set MeasureTheory Filter
open scoped Topology

/-- Time derivative of the spatial integral on a compact segment. The global
time extension is convenient for classical fields and no growth bound at
large |t| or |x| occurs in this lemma. -/
theorem integral_time_derivative (a b t : ℝ) (dens rate : ℝ → ℝ → ℝ)
    (hd : ∀ s, Continuous (dens s)) (hr : Continuous (Function.uncurry rate))
    (ht : ∀ x ∈ uIcc a b, ∀ s, HasDerivAt (fun v => dens v x) (rate s x) s) :
    HasDerivAt (fun s => ∫ x in a..b, dens s x) (∫ x in a..b, rate t x) t := by
  let S := Icc (t-1) (t+1)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (S ×ˢ uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hr.continuousOn
  have hrc : Continuous (rate t) := hr.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := dens) (F' := rate) (bound := fun _ => C) hS
    (.of_forall fun s => (hd s).aestronglyMeasurable) ((hd t).intervalIntegrable a b)
    hrc.aestronglyMeasurable
    (.of_forall fun x hx s hs => hC (s,x) ⟨hs, uIoc_subset_uIcc hx⟩)
    (intervalIntegrable_const) (.of_forall fun x hx s _ => ht x (uIoc_subset_uIcc hx) s)).2

/-- Integrate a pointwise balance with two bulk densities and one spatial
flux. For J, use the positive Sobolev density, the cubic remainder, and
the weighted flux minus the Green flux respectively. -/
theorem integral_balance (a b t : ℝ) (dens rate : ℝ → ℝ → ℝ)
    (bulk flux flux₁ err : ℝ → ℝ)
    (ht : HasDerivAt (fun s => ∫ x in a..b, dens s x) (∫ x in a..b, rate t x) t)
    (hs : ∀ x ∈ uIcc a b, HasDerivAt flux (flux₁ x) x)
    (hb : IntervalIntegrable bulk volume a b)
    (hf : IntervalIntegrable flux₁ volume a b)
    (he : IntervalIntegrable err volume a b)
    (hbalance : ∀ x ∈ uIcc a b, rate t x = (bulk x + flux₁ x) + err x) :
    HasDerivAt (fun s => ∫ x in a..b, dens s x)
      ((∫ x in a..b, bulk x) + (flux b - flux a) + ∫ x in a..b, err x) t := by
  have hchange := intervalIntegral.integral_congr (μ := volume) hbalance
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hs hf,
    ← intervalIntegral.integral_add hb hf, ← intervalIntegral.integral_add (hb.add hf) he]
  exact hchange ▸ ht

/-- Pointwise rate for the full functional. F denotes 6z+z²/2 and H denotes
Θₓₓ. Inputs are the two evolution equations and the lifted Airy equation.
The terms in parentheses are precisely the differentiated fluxes. -/
theorem moment_rate (k w z y z₁ z₃ zt F F₁ F₃ Ft H H₁ H₃ Ht : ℝ)
    (hF : Ft + F₁ + F₃ = -(z*y*z₁))
    (hH : Ht + H₁ + H₃ = 0)
    (hz : zt + z₁ + z₃ = -(y*z₁/2)) :
    Ft*H + F*Ht - (-4*k*z^2 + 2*w*z*zt) =
      3*k*(z^2 + z₁^2) +
        ((k*z^2 + 2*w*z*z₁ + 2*w*z*z₃ - 3*k*z₁^2) -
        ((F₁ + F₃)*H + F*(H₁ + H₃))) + (w-H)*z*y*z₁ := by
  linear_combination H*hF + F*hH - (2*w*z)*hz

end KdV.Moment
