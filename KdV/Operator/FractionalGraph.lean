module

public import KdV.Operator.Balakrishnan
public import KdV.Operator.SingleValued

@[expose] public section
noncomputable section

namespace KdV
open Set

theorem ShiftFamily.G_injective {L : ℝ} (R : ShiftFamily L) (hL : 0 < L) :
    Function.Injective R.G := by
  intro a b h
  exact operatorGraph_singleValued hL ((R.graph _ _).mpr rfl) ((R.graph _ _).mpr h)

def ShiftFamily.inverseIter {L : ℝ} (R : ShiftFamily L) : ℕ → (IntervalL2 L →L[ℝ] IntervalL2 L)
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => R.G.comp (R.inverseIter n)

theorem ShiftFamily.integer_action {L : ℝ} (R : ShiftFamily L) {x y : IntervalL2 L} (n : ℕ)
    (h : IntegerGraph L n x y) : x = R.inverseIter n y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,h₁,h₂⟩ := h
    rw [(R.graph x z).mp h₁,ih h₂]; rfl

theorem ShiftFamily.inverseIter_injective {L : ℝ} (R : ShiftFamily L) (hL : 0 < L) (n : ℕ) :
    Function.Injective (R.inverseIter n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact (R.G_injective hL).comp ih

private theorem regularizer_commutes_iter {L : ℝ} (R : ShiftFamily L) {a : ℝ} (ha : a ∈ Ioo 0 1)
    (n : ℕ) (x : IntervalL2 L) :
    R.regularizedPower a (R.inverseIter n x) = R.inverseIter n (R.regularizedPower a x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.regularizedPower a (R.G _) = R.G _
    rw [R.regularized_commute ha]; exact congrArg R.G ih

/-- For s=n+α with 0<α<1, regularize the symbol z^s by z^(-(n+1)).
The resulting bounded numerator is z^(α−1); the denominator is G^(n+1).
At integer s=n one uses numerator I and denominator G^n. -/
def ShiftFamily.denominator {L : ℝ} (R : ShiftFamily L) (s : ℝ) :=
  if s = (⌊s⌋₊ : ℝ) then R.inverseIter ⌊s⌋₊ else R.inverseIter (⌊s⌋₊+1)

def ShiftFamily.numerator {L : ℝ} (R : ShiftFamily L) (s : ℝ) :=
  if s = (⌊s⌋₊ : ℝ) then ContinuousLinearMap.id ℝ (IntervalL2 L)
  else R.regularizedPower (s-⌊s⌋₊)

def ShiftFamily.powerEquation {L : ℝ} (R : ShiftFamily L) (s : ℝ) :
    (IntervalL2 L × IntervalL2 L) →L[ℝ] IntervalL2 L :=
  (R.numerator s).comp (ContinuousLinearMap.fst ℝ _ _) -
    (R.denominator s).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The concrete closed graph with the induced graph norm. -/
def ShiftFamily.powerGraph {L : ℝ} (R : ShiftFamily L) (s : ℝ) : Submodule ℝ (IntervalL2 L × IntervalL2 L) :=
  (R.powerEquation s).ker

theorem ShiftFamily.powerGraph_closed {L : ℝ} (R : ShiftFamily L) (s : ℝ) :
    IsClosed (R.powerGraph s : Set (IntervalL2 L × IntervalL2 L)) :=
  (R.powerEquation s).isClosed_ker

theorem ShiftFamily.mem_powerGraph {L : ℝ} (R : ShiftFamily L) (s : ℝ) (x y : IntervalL2 L) :
    (x,y) ∈ R.powerGraph s ↔ R.numerator s x = R.denominator s y := sub_eq_zero

def ShiftFamily.inclusion {L : ℝ} (R : ShiftFamily L) (s : ℝ) :
    R.powerGraph s →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp (R.powerGraph s).subtypeL

theorem ShiftFamily.inclusion_injective {L : ℝ} (R : ShiftFamily L) (hL : 0 < L) (s : ℝ) :
    Function.Injective (R.inclusion s) := by
  intro a b hab
  apply Subtype.ext
  apply Prod.ext
  · exact hab
  · have h₁ := (R.mem_powerGraph s _ _).mp a.property
    have h₂ := (R.mem_powerGraph s _ _).mp b.property
    change a.val.1 = b.val.1 at hab
    rw [hab,h₂] at h₁
    by_cases h : s = (⌊s⌋₊ : ℝ)
    · simp only [denominator, ite_eq_left h] at h₁
      exact R.inverseIter_injective hL _ h₁.symm
    · simp only [denominator, ite_eq_right h] at h₁
      exact R.inverseIter_injective hL _ h₁.symm

/-- All smooth compactly supported test states belong to every nonnegative real exponent. -/
theorem ShiftFamily.test_mem_power {L : ℝ} (R : ShiftFamily L) {s : ℝ} (hs : 0 ≤ s)
    (ψ : SmoothInput L) : ∃ v : R.powerGraph s, R.inclusion s v = testState ψ := by
  let n := ⌊s⌋₊
  let x := testState ψ
  by_cases h : s = (⌊s⌋₊ : ℝ)
  · let y := testState (testKdV^[n] ψ)
    have he : x = R.inverseIter n y := R.integer_action n (test_in_integerGraph n ψ)
    have hmem : (x,y) ∈ R.powerGraph s := (R.mem_powerGraph ..).mpr (by simpa only [numerator,denominator,ite_eq_left h,ContinuousLinearMap.id_apply] using he)
    exact ⟨⟨(x,y),hmem⟩,rfl⟩
  · let a := s - (n:ℝ)
    have ha : a ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm h)),
      by dsimp [a,n]; linarith [Nat.lt_floor_add_one s]⟩
    let b := testState (testKdV^[n+1] ψ)
    have he : x = R.inverseIter (n+1) b := R.integer_action (n+1) (test_in_integerGraph (n+1) ψ)
    let y := R.regularizedPower a b
    have hmem : (x,y) ∈ R.powerGraph s := by
      apply (R.mem_powerGraph ..).mpr
      simp only [numerator,denominator,ite_eq_right h]
      rw [he]
      exact regularizer_commutes_iter R ha (n+1) b
    exact ⟨⟨(x,y),hmem⟩,rfl⟩

end KdV
