module

public import KdV.Operator.Accretive

@[expose] public section
noncomputable section

namespace KdV
open Set
open scoped RealInnerProductSpace

/-- G=A⁻¹ and K(t)=A(t+A)⁻¹=(I+tG)⁻¹ on the positive real axis. -/
structure ShiftFamily (L : ℝ) where
  G : IntervalL2 L →L[ℝ] IntervalL2 L
  graph : ∀ x f, OperatorGraph L x f ↔ x = G f
  K : ℝ → (IntervalL2 L →L[ℝ] IntervalL2 L)
  left : ∀ {t}, 0 < t → ∀ x, K t (x+t • G x) = x
  right : ∀ {t}, 0 < t → ∀ x, K t x + t • G (K t x) = x
  contract : ∀ {t}, 0 < t → ∀ x, ‖K t x‖ ≤ ‖x‖

theorem shifts_exist {L : ℝ} (hc : Critical L) : Nonempty (ShiftFamily L) := by
  obtain ⟨G,hG⟩ := real_green_inverse hc
  have hpos (x : IntervalL2 L) : 0 ≤ ⟪G x,x⟫ := by
    rw [real_inner_comm, operator_energy hc ((hG _ _).mpr rfl)]; positivity
  have hex (s : ℝ) : ∃ U : IntervalL2 L ≃L[ℝ] IntervalL2 L, ∀ x, U x = x + (max s 0) • G x := by
    let T : IntervalL2 L →L[ℝ] IntervalL2 L := ContinuousLinearMap.id ℝ _ + max s 0 • G
    let B : IntervalL2 L →L[ℝ] IntervalL2 L →L[ℝ] ℝ := (innerSL ℝ).comp T
    have hB : IsCoercive B := by
      refine ⟨1,by norm_num,?_⟩
      intro x
      change 1*‖x‖*‖x‖ ≤ ⟪x+(max s 0) • G x,x⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith only [mul_nonneg (le_max_right s 0) (hpos x)]
    exact ⟨hB.continuousLinearEquivOfBilin,fun x =>
      (hB.unique_continuousLinearEquivOfBilin (f := T x) (fun _ => rfl)).symm⟩
  choose U hU using hex
  let K := fun t => (U t).symm.toContinuousLinearMap
  have hu {s} (hs : 0 < s) (x) : U s x = x + s • G x := by simpa [max_eq_left hs.le] using hU s x
  have hk {s} (hs : 0 < s) (x) : K s x + s • G (K s x) = x := by
    rw [← hu hs]; exact (U s).apply_symm_apply x
  refine ⟨⟨G,hG,K,?_,fun h x => hk h x,?_⟩⟩
  · intro s hs x; rw [← hu hs]; exact (U s).symm_apply_apply x
  · intro s hs b
    let y := K s b
    have h : ‖y‖^2 ≤ ⟪b,y⟫ := by
      rw [← hk hs b,inner_add_left, real_inner_smul_left]
      change ‖y‖^2 ≤ ⟪y,y⟫ + s*⟪G y,y⟫
      rw [real_inner_self_eq_norm_sq]; linarith [mul_nonneg hs.le (hpos y)]
    have h' := h.trans (real_inner_le_norm b y)
    change ‖y‖ ≤ ‖b‖
    rcases (norm_nonneg y).eq_or_lt with h0 | hp
    · rw [← h0]; exact norm_nonneg _
    · exact (le_of_mul_le_mul_right (by simpa [pow_two] using h') hp)

theorem ShiftFamily.difference {L : ℝ} (R : ShiftFamily L) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : IntervalL2 L) :
    R.K s x - R.K t x = (t-s) • R.K s (R.G (R.K t x)) := by
  let y := R.K t x
  have H1 := R.right ht x
  change y + t • R.G y = x at H1
  have H2 := R.left hs y
  rw [map_add, map_smul] at H2
  have H3 := congrArg (R.K s) H1
  rw [map_add, map_smul] at H3
  change R.K s x - y = (t-s) • R.K s (R.G y)
  calc
    _ = (R.K s y + t • R.K s (R.G y)) - (R.K s y + s • R.K s (R.G y)) := congrArg₂ (· - ·) H3.symm H2.symm
    _ = _ := by rw [sub_smul]; abel

theorem ShiftFamily.continuous_shift {L : ℝ} (R : ShiftFamily L) (x : IntervalL2 L) :
    ContinuousOn (fun t => R.K t x) (Ioi 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let M := ‖R.G (R.K t x)‖
  have hm : 0 < M+1 := by dsimp [M]; positivity
  refine ⟨ε/(M+1),div_pos hε hm,?_⟩
  intro s hs hd
  rw [dist_eq_norm,R.difference hs ht x,norm_smul,Real.norm_eq_abs]
  rw [Real.dist_eq, abs_sub_comm] at hd
  have hx := R.contract hs (R.G (R.K t x))
  calc
    _ ≤ |t-s| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ ≤ |t-s| * (M+1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hm).mp hd

theorem ShiftFamily.core_bound {L : ℝ} (R : ShiftFamily L) {x a : IntervalL2 L}
    (hg : OperatorGraph L x a) {t : ℝ} (ht : 0 < t) :
    ‖R.K t x‖ ≤ 2*‖a‖/t := by
  have he := R.left ht a
  rw [map_add,map_smul,← (R.graph x a).mp hg] at he
  have h : t • R.K t x = a - R.K t a := eq_sub_iff_add_eq.mpr (by simpa [add_comm] using he)
  have hk := calc ‖t • R.K t x‖ = ‖a-R.K t a‖ := congrArg (fun z : IntervalL2 L => ‖z‖) h
                  _ ≤ ‖a‖+‖R.K t a‖ := norm_sub_le .. 
                  _ ≤ 2*‖a‖ := by linarith [R.contract ht a]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm] at hk
  exact (le_div_iff₀ ht).mpr hk

end KdV
