module

public import KdV.Spectrum.Length
public import KdV.Spectrum.Phase

@[expose] public section
noncomputable section

namespace KdV.Spectrum

/-- Dispersion relation, frequency ordering and integral-period spacing. -/
structure FrequencyData (L : ℝ) (k l : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  hab : a < b
  hbc : b < c
  hp : p ≠ 0
  ha : a-a^3 = p
  hb : b-b^3 = p
  hc : c-c^3 = p
  phaseA : a*L = angle (2*k+l)
  phaseB : b*L = a*L + k*(2*Real.pi)
  phaseC : c*L = b*L + l*(2*Real.pi)

theorem frequencies {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hc : (2*k+l)%3 ≠ 0) :
    Nonempty (FrequencyData (length k l) k l) := by
  let q : ℝ := Real.sqrt ((form k l : ℝ) / 3)
  have hq : 0 < q := by dsimp [q, form]; positivity
  have hq2 : 3*q^2 = (k:ℝ)^2 + k*l + (l:ℝ)^2 := by
    dsimp [q]; rw [Real.sq_sqrt (by positivity)]; unfold form; push_cast; ring
  let a : ℝ := -(2*k+l)/(3*q)
  let b : ℝ := ((k:ℝ)-l)/(3*q)
  let c : ℝ := ((k:ℝ)+2*l)/(3*q)
  have ha : a < 0 := by exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hc' : 0 < c := by dsimp [c]; positivity
  have hkl : k ≠ l := by rintro rfl; apply hc; omega
  have hb : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hkl)) (by positivity)
  have H : a^2+a*b+b^2 = 1 := by
    dsimp [a,b]
    field_simp [ne_of_gt hq]
    nlinarith [hq2]
  have S : c = -(a+b) := by dsimp [c,a,b]; ring
  have hab : a < b := by dsimp [a,b]; apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith [show (0:ℝ)<k by exact_mod_cast hk]
  have hbc : b < c := by dsimp [b,c]; apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith [show (0:ℝ)<l by exact_mod_cast hl]
  let p := -(a*b*c)
  have hp : p ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha.ne hb) hc'.ne')
  refine ⟨⟨a,b,c,p,hab,hbc,hp,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [p]; rw [S]; linear_combination -a * H
  · dsimp [p]; rw [S]; linear_combination -b * H
  · dsimp [p]; rw [S]; linear_combination (a+b)* H
  · change a*(2*Real.pi*q) = _
    unfold a angle; push_cast; field_simp [ne_of_gt hq]
  · change b*(2*Real.pi*q) = a*(2*Real.pi*q) + _
    unfold a b; field_simp [ne_of_gt hq]; ring
  · change c*(2*Real.pi*q) = b*(2*Real.pi*q) + _
    unfold b c; field_simp [ne_of_gt hq]; ring

end KdV.Spectrum
