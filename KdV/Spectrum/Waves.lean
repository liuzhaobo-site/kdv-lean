module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace KdV.Spectrum

def mix (a b c A B C : ℝ) := (b-c)*A + (c-a)*B + (a-b)*C

def jet (j : ℕ) (r p d t x : ℝ) : ℝ :=
  r^j * Real.cos (r*x - p*t + d + j*(Real.pi/2))

def modeJet (j : ℕ) (a b c p d t x : ℝ) : ℝ :=
  mix a b c (jet j a p d t x) (jet j b p d t x) (jet j c p d t x)

private theorem mix_diff {f g h : ℝ → ℝ} {x A B C : ℝ}
    (a b c : ℝ) (hf : HasDerivAt f A x) (hg : HasDerivAt g B x) (hh : HasDerivAt h C x) :
    HasDerivAt (fun u => mix a b c (f u) (g u) (h u)) (mix a b c A B C) x := by
  exact ((hf.const_mul (b-c)).add (hg.const_mul (c-a))).add (hh.const_mul (a-b))

theorem jet_x (j : ℕ) (r p d t x : ℝ) :
    HasDerivAt (jet j r p d t) (jet (j+1) r p d t x) x := by
  have h := (((((hasDerivAt_id x).const_mul r).sub_const (p*t)).add_const d).add_const
    ((j:ℝ)*(Real.pi/2))).cos.const_mul (r^j)
  convert h using 1
  · rfl
  · unfold jet
    push_cast
    rw [show r*x-p*t+d+((j:ℝ)+1)*(Real.pi/2) =
      (r*x-p*t+d+(j:ℝ)*(Real.pi/2))+Real.pi/2 by ring, Real.cos_add_pi_div_two]
    simp [pow_succ]
    ring

theorem modeJet_x (j : ℕ) (a b c p d t x : ℝ) :
    HasDerivAt (modeJet j a b c p d t) (modeJet (j+1) a b c p d t x) x :=
  mix_diff a b c (jet_x j a p d t x) (jet_x j b p d t x) (jet_x j c p d t x)

theorem modeJet_iterated (j : ℕ) (a b c p d t : ℝ) :
    iteratedDeriv j (modeJet 0 a b c p d t) = modeJet j a b c p d t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (modeJet_x j a b c p d t x).deriv

private theorem jet_time {r p : ℝ} (hr : r - r^3 = p) (d t x : ℝ) :
    HasDerivAt (fun s => jet 0 r p d s x) (-(jet 1 r p d t x + jet 3 r p d t x)) t := by
  have h := ((((hasDerivAt_id t).const_mul p).const_sub (r*x)).add_const d).cos
  convert h using 1
  · simp [jet]
  · simp only [jet, Nat.cast_ofNat, pow_one, Nat.cast_one, one_mul, id_eq]
    rw [show r*x-p*t+d+3*(Real.pi/2) = ((r*x-p*t+d)+Real.pi/2)+Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two]
    rw [← hr]
    ring

theorem mode_pde {a b c p : ℝ} (ha : a-a^3 = p) (hb : b-b^3 = p)
    (hc : c-c^3 = p) (d t x : ℝ) :
    deriv (fun s => modeJet 0 a b c p d s x) t +
      deriv (modeJet 0 a b c p d t) x + iteratedDeriv 3 (modeJet 0 a b c p d t) x = 0 := by
  have h := (mix_diff a b c (jet_time ha d t x) (jet_time hb d t x) (jet_time hc d t x)).deriv
  change deriv (fun s => modeJet 0 a b c p d s x) t = _ at h
  rw [h,
    (modeJet_x 0 a b c p d t x).deriv, modeJet_iterated]
  unfold modeJet mix
  ring

theorem mode_smooth (a b c p d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => modeJet 0 a b c p d z.1 z.2) := by
  simp only [modeJet, mix, jet]
  fun_prop

end KdV.Spectrum
