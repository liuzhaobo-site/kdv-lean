module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Nonautonomous Cauchy-Lipschitz existence on a full compact interval.
The uniform size of a local time step is independent of the initial value.
Dyadic bisection joins such solutions from either endpoint. -/
namespace KdV.Lift

open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def IsSegmentSolution (V : ℝ → E → E) (a b : ℝ) (u : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt u (V t (u t)) (Icc a b) t

omit [CompleteSpace E] in
theorem join_segment_solutions {V : ℝ → E → E} {a m b : ℝ} {u v : ℝ → E}
    (ham : a ≤ m) (hmb : m ≤ b) (hu : IsSegmentSolution V a m u)
    (hv : IsSegmentSolution V m b v) (heq : u m = v m) :
    ∃ w, IsSegmentSolution V a b w ∧ w a = u a ∧ w b = v b := by
  let w := fun x => if x ≤ m then u x else v x
  have wl (x) (hx : x ∈ Icc a m) : w x = u x := by simp [w,hx.2]
  have wr (x) (hx : x ∈ Icc m b) : w x = v x := by
    rcases eq_or_lt_of_le hx.1 with rfl | h
    · simp [w, heq]
    · simp [w,h.not_ge]
  refine ⟨w, ?_, wl a ⟨le_rfl,ham⟩, wr b ⟨hmb,le_rfl⟩⟩
  intro x _
  have l : HasDerivWithinAt w (V x (w x)) (Icc a m) x := by
    by_cases hx : x ∈ Icc a m
    · rw [wl x hx]
      exact (hu x hx).congr_of_mem wl hx
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Icc.closure_eq]
  have r : HasDerivWithinAt w (V x (w x)) (Icc m b) x := by
    by_cases hx : x ∈ Icc m b
    · rw [wr x hx]
      exact (hv x hx).congr_of_mem wr hx
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Icc.closure_eq]
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  exact l.hasFDerivWithinAt.union r.hasFDerivWithinAt

private theorem short_segment {V : ℝ → E → E} {a b : ℝ} {K B : NNReal}
    (hs : (b-a)*((K : ℝ)+1) ≤ 1)
    (hl : ∀ s ∈ Icc a b, LipschitzWith K (V s))
    (hc : ∀ p, ContinuousOn (fun s => V s p) (Icc a b))
    (hb : ∀ s ∈ Icc a b, ‖V s 0‖ ≤ B)
    (t₀ : Icc a b) (p : E) : ∃ u, u t₀ = p ∧ IsSegmentSolution V a b u := by
  let R : NNReal := K * ‖p‖₊ + B + 1
  have hsize (s) (hst : s ∈ Icc a b) (x) (hx : x ∈ closedBall p (R : ℝ)) :
      ‖V s x‖ ≤ ((K : ℝ)+1)*(R : ℝ) := by
    have hdist : dist x p ≤ (R : ℝ) := hx
    have h1 := (hl s hst).dist_le_mul x 0
    rw [dist_zero_right] at h1
    have h2 := dist_triangle (V s x) (V s 0) 0
    simp only [dist_zero_right] at h2
    have h3 := dist_triangle x p 0
    simp only [dist_zero_right] at h3
    have hu := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left hdist _)) K.coe_nonneg
    have hp : (K : ℝ)*‖p‖ + (B : ℝ) ≤ R := by
      change _ ≤ (K : ℝ)*‖p‖ + (B : ℝ) + 1
      linarith
    linarith [hb s hst]
  have pl : IsPicardLindelof V t₀ p R 0 ((K+1)*R) K := by
    constructor
    · exact fun s hx => (hl s hx).lipschitzOnWith
    · exact fun x _ => hc x
    · exact hsize
    · simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_zero, sub_zero]
      have hm : max (b-(t₀ : ℝ)) ((t₀ : ℝ)-a) ≤ b-a := by
        apply max_le <;> linarith [t₀.2.1, t₀.2.2]
      have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ (K:ℝ)+1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (hm'.trans hs) R.coe_nonneg]
  exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global-on-the-segment existence with initial data at either endpoint,
including backward evolution from terminal Cauchy data. -/
theorem bounded_lipschitz_segment {V : ℝ → E → E} {a b : ℝ} {K : NNReal}
    (hab : a ≤ b) (hl : ∀ s ∈ Icc a b, LipschitzWith K (V s))
    (hc : ∀ p, ContinuousOn (fun s => V s p) (Icc a b)) (p : E) :
    ∀ t₀, t₀ = a ∨ t₀ = b → ∃ u, u t₀ = p ∧ IsSegmentSolution V a b u := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  let B := C.toNNReal
  have hb (s) (hx : s ∈ Icc a b) : ‖V s 0‖ ≤ B := (hC s hx).trans (Real.le_coe_toNNReal C)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)*((K:ℝ)+1)) (show (1:ℝ)<2 by norm_num)
  suffices step : ∀ (n : ℕ) (l r : ℝ), a ≤ l → l ≤ r → r ≤ b →
      (r-l)*((K:ℝ)+1) ≤ 2^n → ∀ (p : E) (t₀ : ℝ), t₀ = l ∨ t₀ = r →
      ∃ u, u t₀ = p ∧ IsSegmentSolution V l r u by
    exact step n a b le_rfl hab le_rfl hn.le p
  intro n
  induction n with
  | zero =>
    intro l r hal hlr hrb hsize p t₀ h₀
    have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hal hrb
    have hmem : t₀ ∈ Icc l r := by
      rcases h₀ with rfl | rfl
      · exact ⟨le_rfl,hlr⟩
      · exact ⟨hlr,le_rfl⟩
    exact short_segment (by simpa using hsize) (fun s hs => hl s (hsub hs))
      (fun x => (hc x).mono hsub) (fun s hs => hb s (hsub hs)) ⟨t₀,hmem⟩ p
  | succ n ih =>
    intro l r hal hlr hrb hsize p t₀ h₀
    let m := (l+r)/2
    have hlm : l ≤ m := by dsimp [m]; linarith
    have hmr : m ≤ r := by dsimp [m]; linarith
    rw [pow_succ] at hsize
    have s₁ : (m-l)*((K:ℝ)+1) ≤ 2^n := by dsimp [m]; linarith
    have s₂ : (r-m)*((K:ℝ)+1) ≤ 2^n := by dsimp [m]; linarith
    rcases h₀ with rfl | rfl
    · obtain ⟨u,hu,du⟩ := ih _ _ hal hlm (hmr.trans hrb) s₁ p _ (Or.inl rfl)
      obtain ⟨v,hv,dv⟩ := ih _ _ (hal.trans hlm) hmr hrb s₂ (u m) _ (Or.inl rfl)
      obtain ⟨w,dw,hwa,_⟩ := join_segment_solutions hlm hmr du dv hv.symm
      exact ⟨w,hwa.trans hu,dw⟩
    · obtain ⟨v,hv,dv⟩ := ih _ _ (hal.trans hlm) hmr hrb s₂ p _ (Or.inr rfl)
      obtain ⟨u,hu,du⟩ := ih _ _ hal hlm (hmr.trans hrb) s₁ (v m) _ (Or.inr rfl)
      obtain ⟨w,dw,_,hwb⟩ := join_segment_solutions hlm hmr du dv hu
      exact ⟨w,hwb.trans hv,dw⟩

end KdV.Lift
