module
public import KdV.Operator.PrincipalIntegral

@[expose] public section
noncomputable section
namespace KdV
open Set

/-- `G^m` is the ordinary power in the Banach algebra of bounded complex
operators. It is the inverse of the m-fold graph iterate of the differential operator. -/
theorem ShiftFamily.complex_inverse_pow {L : ℝ} (R : ShiftFamily L) (hc : Critical L) (m : ℕ) :
    kdVAxisResolvent hc 0 ^ m = complexify (R.inverseIter m) := by
  induction m with
  | zero =>
    ext1 x
    apply complex_ext <;> simp only [pow_zero,one_apply_eq_self,(complexify_parts ..).1,
      (complexify_parts ..).2,ShiftFamily.inverseIter,ContinuousLinearMap.id_apply]
  | succ m ih =>
    rw [pow_succ',ih,R.axis_zero_eq hc]
    ext1 x
    apply complex_ext <;> simp only [mul_apply_eq_comp,(complexify_parts ..).1,
      (complexify_parts ..).2,ShiftFamily.inverseIter,ContinuousLinearMap.comp_apply]

def KdVComplexIterate (L : ℝ) : ℕ → IntervalCL2 L → IntervalCL2 L → Prop
  | 0,x,y => x=y
  | m+1,x,y => ∃ z, ComplexOperatorGraph L x z ∧ KdVComplexIterate L m z y

theorem kdVComplexIterate_iff {L : ℝ} (hc : Critical L) (m : ℕ) (x y : IntervalCL2 L) :
    KdVComplexIterate L m x y ↔ x = (kdVAxisResolvent hc 0 ^ m) y := by
  induction m generalizing x with
  | zero => simp [KdVComplexIterate]
  | succ m ih => simp only [KdVComplexIterate,kdVAxisResolvent_zero hc,ih,exists_eq_right,pow_succ',mul_apply_eq_comp]

/-- For `s = m+α`, `0<α<1`, the regularizer is `z^(-(m+1))` and the
remaining bounded symbol is the negative power with `β=1-α`. At integers the
definition is the graph of the ordinary iterate, and at zero the identity. -/
def KdVPrincipalGraph {L : ℝ} (hc : Critical L) (s : ℝ) (x y : IntervalCL2 L) : Prop :=
  if s = (⌊s⌋₊ : ℝ) then KdVComplexIterate L ⌊s⌋₊ x y
  else KdVComplexIterate L (⌊s⌋₊+1) (kdVNegativeFraction hc (1-(s-⌊s⌋₊)) x) y

theorem kdVPrincipalGraph_nat {L : ℝ} (hc : Critical L) (m : ℕ) (x y : IntervalCL2 L) :
    KdVPrincipalGraph hc (m:ℝ) x y ↔ KdVComplexIterate L m x y := by simp [KdVPrincipalGraph]

theorem kdVPrincipalGraph_zero {L : ℝ} (hc : Critical L) (x y : IntervalCL2 L) :
    KdVPrincipalGraph hc 0 x y ↔ x=y := by simpa [KdVComplexIterate] using kdVPrincipalGraph_nat hc 0 x y

theorem kdVPrincipalGraph_eq {L : ℝ} (hc : Critical L) (R : ShiftFamily L) {s : ℝ}
    (hs : 0 ≤ s) (x y : IntervalCL2 L) : KdVPrincipalGraph hc s x y ↔ R.complexPowerGraph s x y := by
  by_cases H : s = (⌊s⌋₊:ℝ)
  · simp only [KdVPrincipalGraph,kdVComplexIterate_iff hc,R.complex_inverse_pow hc,
      ShiftFamily.complexPowerGraph,ShiftFamily.numerator,ShiftFamily.denominator,ite_eq_left H]
    have e : complexify (ContinuousLinearMap.id ℝ (IntervalL2 L)) x = x := by
      exact complex_ext (complexify_parts ..).1 (complexify_parts ..).2
    rw [e]
  · have hα : s-(⌊s⌋₊:ℝ) ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm H)),by linarith [Nat.lt_floor_add_one s]⟩
    have hβ : 1-(s-(⌊s⌋₊:ℝ)) ∈ Ioo 0 1 := ⟨by linarith [hα.2],by linarith [hα.1]⟩
    simp only [KdVPrincipalGraph,kdVComplexIterate_iff hc,R.complex_inverse_pow hc,
      R.negativeFraction_eq hc hβ,sub_sub_cancel,ShiftFamily.complexPowerGraph,
      ShiftFamily.numerator,ShiftFamily.denominator,ite_eq_right H]

theorem kdVPrincipalGraph_real_slice {L : ℝ} (hc : Critical L) (R : ShiftFamily L) {s : ℝ}
    (hs : 0≤s) (x y : IntervalL2 L) :
    KdVPrincipalGraph hc s (embedReal L x) (embedReal L y) ↔ (x,y) ∈ R.powerGraph s :=
  (kdVPrincipalGraph_eq hc R hs ..).trans (R.real_slice ..)

/-- The real graph is cut out directly by the independently specified complex
equation. Its induced norm is the maximum of the state and image L² norms. -/
def kdVRealPrincipalGraph {L : ℝ} (hc : Critical L) (s : ℝ) (hs : 0 ≤ s) :
    Submodule ℝ (IntervalL2 L × IntervalL2 L) where
  carrier := {p | KdVPrincipalGraph hc s (embedReal L p.1) (embedReal L p.2)}
  zero_mem' := by obtain ⟨R⟩ := shifts_exist hc; exact (kdVPrincipalGraph_real_slice hc R hs ..).mpr (R.powerGraph s).zero_mem
  add_mem' := by
    obtain ⟨R⟩ := shifts_exist hc
    intro x y hx hy
    exact (kdVPrincipalGraph_real_slice hc R hs ..).mpr ((R.powerGraph s).add_mem
      ((kdVPrincipalGraph_real_slice hc R hs ..).mp hx) ((kdVPrincipalGraph_real_slice hc R hs ..).mp hy))
  smul_mem' := by
    obtain ⟨R⟩ := shifts_exist hc
    intro a x hx
    exact (kdVPrincipalGraph_real_slice hc R hs ..).mpr ((R.powerGraph s).smul_mem a ((kdVPrincipalGraph_real_slice hc R hs ..).mp hx))

theorem kdVRealPrincipalGraph_eq {L : ℝ} (hc : Critical L) (R : ShiftFamily L) {s : ℝ} (hs : 0≤s) :
    kdVRealPrincipalGraph hc s hs = R.powerGraph s := by
  ext p
  exact kdVPrincipalGraph_real_slice hc R hs ..

def kdVPrincipalInclusion {L : ℝ} (hc : Critical L) (s : ℝ) (hs : 0 ≤ s) :
    kdVRealPrincipalGraph hc s hs →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp (kdVRealPrincipalGraph hc s hs).subtypeL

theorem kdVPrincipal_norm {L : ℝ} (hc : Critical L) {s : ℝ} (hs : 0 ≤ s)
    (p : kdVRealPrincipalGraph hc s hs) : ‖p‖ = max ‖p.val.1‖ ‖p.val.2‖ := rfl

theorem kdVPrincipal_test {L : ℝ} (hc : Critical L) {s : ℝ} (hs : 0 ≤ s) (g : SmoothInput L) :
    ∃ p, kdVPrincipalInclusion hc s hs p = testState g := by
  obtain ⟨R⟩ := shifts_exist hc
  obtain ⟨p,hp⟩ := R.test_mem_power hs g
  exact ⟨⟨p.val,(kdVPrincipalGraph_real_slice hc R hs ..).mpr p.property⟩,hp⟩

end KdV
