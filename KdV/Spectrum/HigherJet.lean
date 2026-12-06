module

public import KdV.Spectrum.Traces

@[expose] public section
noncomputable section

namespace KdV.Spectrum

/-- Time derivative for an arbitrary spatial derivative of a single wave. -/
private theorem jet_t {r p : ℝ} (hr : r-r^3 = p) (j : ℕ) (d t x : ℝ) :
    HasDerivAt (fun s => jet j r p d s x)
      (-(jet (j+1) r p d t x + jet (j+3) r p d t x)) t := by
  let φ := r*x-p*t+d+(j:ℝ)*(Real.pi/2)
  have h := (((((hasDerivAt_id t).const_mul p).const_sub (r*x)).add_const d).add_const
    ((j:ℝ)*(Real.pi/2))).cos.const_mul (r^j)
  convert h using 1
  · rfl
  · unfold jet; push_cast
    rw [show r*x-p*t+d+((j:ℝ)+1)*(Real.pi/2) = φ+Real.pi/2 by dsimp [φ]; ring,
      show r*x-p*t+d+((j:ℝ)+3)*(Real.pi/2) = (φ+Real.pi/2)+Real.pi by dsimp [φ]; ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, pow_add, pow_add]
    simp only [pow_one, id_eq, mul_one, neg_mul, mul_neg, neg_neg]
    change _ = r^j * (Real.sin φ * p)
    rw [← hr]; ring

theorem jet_evolution {a b c p : ℝ} (ha : a-a^3 = p) (hb : b-b^3 = p)
    (hc : c-c^3 = p) (j : ℕ) (d t x : ℝ) :
    deriv (fun s => modeJet j a b c p d s x) t
      + modeJet (j+1) a b c p d t x + modeJet (j+3) a b c p d t x = 0 := by
  have A := (jet_t ha j d t x).const_mul (b-c)
  have B := (jet_t hb j d t x).const_mul (c-a)
  have C := (jet_t hc j d t x).const_mul (a-b)
  have h := ((A.add B).add C).deriv
  change deriv (fun s => modeJet j a b c p d s x) t = _ at h
  rw [h]; unfold modeJet mix; ring

/-- The boundary identities used for the `Θxx` Green flux hold at both ends for all times. -/
theorem higher_boundary {k l : ℕ} {L : ℝ} (F : FrequencyData L k l)
    (d t x : ℝ) (hx : x = 0 ∨ x = L) :
    modeJet 3 F.a F.b F.c F.p d t x = 0 ∧
    modeJet 2 F.a F.b F.c F.p d t x + modeJet 4 F.a F.b F.c F.p d t x = 0 := by
  let z := fun j => modeJet j F.a F.b F.c F.p d
  have h0 : ∀ s, z 0 s x = 0 := by
    intro s
    rcases hx with rfl | rfl
    · exact (boundary_jet F d s).1
    · exact (boundary_jet F d s).2.1
  have h1 : ∀ s, z 1 s x = 0 := by
    intro s
    rcases hx with rfl | rfl
    · exact (boundary_jet F d s).2.2.1
    · exact (boundary_jet F d s).2.2.2.1
  have H0 := jet_evolution F.ha F.hb F.hc 0 d t x
  have H1 := jet_evolution F.ha F.hb F.hc 1 d t x
  change deriv (fun s => z 0 s x) t + z 1 t x + z 3 t x = 0 at H0
  change deriv (fun s => z 1 s x) t + z 2 t x + z 4 t x = 0 at H1
  simp only [h0, h1, deriv_const, zero_add] at H0 H1
  exact ⟨H0,H1⟩

end KdV.Spectrum
