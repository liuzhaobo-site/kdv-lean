module

public import KdV.Spectrum.Frequencies
public import KdV.Spectrum.Waves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

namespace KdV.Spectrum
open Real

variable {L : ℝ} {k l : ℕ} (F : FrequencyData L k l)

private theorem periodic_slices (s : ℝ) :
    cos (F.b*L+s) = cos (F.a*L+s) ∧ cos (F.c*L+s) = cos (F.a*L+s) ∧
    sin (F.b*L+s) = sin (F.a*L+s) ∧ sin (F.c*L+s) = sin (F.a*L+s) := by
  have b := F.phaseB
  have c := F.phaseC
  have B : F.b*L+s = (F.a*L+s) + k*(2*Real.pi) := by linarith
  have C : F.c*L+s = (F.b*L+s) + l*(2*Real.pi) := by linarith
  simp [C, B, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- All-time double Dirichlet traces and the two initial curvatures. -/
theorem boundary_jet (d t : ℝ) :
    let z := fun j => modeJet j F.a F.b F.c F.p d
    let V := (F.b-F.a)*(F.c-F.b)*(F.c-F.a)
    z 0 t 0 = 0 ∧ z 0 t L = 0 ∧ z 1 t 0 = 0 ∧ z 1 t L = 0 ∧
    z 2 0 0 = V*cos d ∧ z 2 0 L = V*cos (F.a*L+d) := by
  dsimp only
  simp only [modeJet, mix, jet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, one_mul, zero_mul, add_zero, mul_zero, zero_sub, sub_zero]
  have r0 := periodic_slices F (-F.p*t+d)
  have r2 := periodic_slices F d
  simp only [neg_mul] at r0
  rw [show (F.b*L-F.p*t+d) = F.b*L+(-(F.p*t)+d) by ring,
      show (F.c*L-F.p*t+d) = F.c*L+(-(F.p*t)+d) by ring,
      show (F.a*L-F.p*t+d) = F.a*L+(-(F.p*t)+d) by ring]
  simp only [show (2:ℝ)*(Real.pi/2) = Real.pi by ring, cos_add_pi, cos_add_pi_div_two,
    r0.1, r0.2.1, r0.2.2.1, r0.2.2.2, r2.1, r2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring


private def primitive (r d x : ℝ) := (1-r^2)*sin (r*x+d)

private theorem primitive_deriv {r p : ℝ} (hr : r-r^3 = p) (d x : ℝ) :
    HasDerivAt (primitive r d) (p * jet 0 r p d 0 x) x := by
  have h := (((hasDerivAt_id x).const_mul r).add_const d).sin.const_mul (1-r^2)
  convert h using 1
  · rfl
  · simp [jet]; rw [← hr]; ring

/-- Integrating the three explicit waves gives a nonzero signed initial mean. -/
theorem initial_mean (d : ℝ) :
    F.p * (∫ x in 0..L, modeJet 0 F.a F.b F.c F.p d 0 x) =
      (F.b-F.a)*(F.c-F.b)*(F.c-F.a)*(sin (F.a*L+d) - sin d) := by
  let G := fun x => mix F.a F.b F.c (primitive F.a d x) (primitive F.b d x) (primitive F.c d x)
  have hd (x : ℝ) : HasDerivAt G (F.p * modeJet 0 F.a F.b F.c F.p d 0 x) x := by
    have a := (primitive_deriv F.ha d x).const_mul (F.b-F.c)
    have b := (primitive_deriv F.hb d x).const_mul (F.c-F.a)
    have c := (primitive_deriv F.hc d x).const_mul (F.a-F.b)
    convert (a.add b).add c using 1
    · rfl
    · unfold modeJet mix; ring
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold modeJet jet mix; fun_prop) _ _)]
  rcases periodic_slices F d with ⟨_,_,hb,hc⟩
  simp [G, primitive, mix, hb, hc]
  ring

end KdV.Spectrum
