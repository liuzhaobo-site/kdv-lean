module
public import KdV.Control.CompatibilityData
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open Set
namespace KdV

theorem initialJet_recurrence {L : ℝ} (ψ : SmoothInput L) (n : ℕ) (x : ℝ) :
    initialJet ψ (n+1) x + testKdV (initialJet ψ n) x +
      ∑ j : Fin (n+1), (n.choose j : ℝ) * initialJet ψ j x * testDerivative (initialJet ψ (n-j)) x = 0 := by
  let ev : SmoothInput L →ₗ[ℝ] ℝ := {
    toFun := fun g => g x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : initialJet ψ (n+1) = -testKdV (initialJet ψ n) -
      ∑ j : Fin (n+1), (n.choose j : ℝ) • testMul (initialJet ψ j) (testDerivative (initialJet ψ (n-j))) := by
    rw [initialJet]
  have h := congrArg ev he
  rw [map_sub,map_neg,map_sum] at h
  simp only [map_smul] at h
  change initialJet ψ (n+1) x = -testKdV (initialJet ψ n) x -
    ∑ j : Fin (n+1), (n.choose j : ℝ) * (initialJet ψ j x * testDerivative (initialJet ψ (n-j)) x) at h
  simp only [mul_assoc]
  linarith

/-- The actual Taylor polynomial, with terms up to cubic order in time. -/
def timePoly (p : ℕ → ℝ) (s : ℝ) := p 0 + s*p 1 + s^2/2*p 2 + s^3/6*p 3
def timePoly₁ (p : ℕ → ℝ) (s : ℝ) := p 1 + s*p 2 + s^2/2*p 3
def timePoly₂ (p : ℕ → ℝ) (s : ℝ) := p 2 + s*p 3

theorem timePoly_derivatives (p : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (timePoly p) (timePoly₁ p s) s ∧ HasDerivAt (timePoly₁ p) (timePoly₂ p s) s ∧
    HasDerivAt (timePoly₂ p) (p 3) s := by
  let h := hasDerivAt_id s
  constructor
  · unfold timePoly timePoly₁
    convert (((((h.mul_const (p 1)).const_add (p 0)).add (((h.pow 2).div_const 2).mul_const (p 2)))).add
      (((h.pow 3).div_const 6).mul_const (p 3))) using 1 <;>
        (try funext u) <;> simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq] <;> ring
  constructor
  · unfold timePoly₁ timePoly₂
    convert (((h.mul_const (p 2)).const_add (p 1)).add (((h.pow 2).div_const 2).mul_const (p 3))) using 1 <;>
      (try funext u) <;> simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq] <;> ring
  · unfold timePoly₂
    simpa using ((h.mul_const (p 3)).const_add (p 2))

def prehistoryResidual (v dv dx : ℕ → ℝ) (s : ℝ) :=
  timePoly₁ v s + timePoly dv s + timePoly v s * timePoly dx s
def prehistoryResidual₁ (v dv dx : ℕ → ℝ) (s : ℝ) :=
  timePoly₂ v s + timePoly₁ dv s + timePoly₁ v s * timePoly dx s + timePoly v s * timePoly₁ dx s
def prehistoryResidual₂ (v dv dx : ℕ → ℝ) (s : ℝ) :=
  v 3 + timePoly₂ dv s + timePoly₂ v s * timePoly dx s +
    2*timePoly₁ v s * timePoly₁ dx s + timePoly v s * timePoly₂ dx s

theorem prehistory_residual_derivatives (v a b : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (prehistoryResidual v a b) (prehistoryResidual₁ v a b s) s ∧
    HasDerivAt (prehistoryResidual₁ v a b) (prehistoryResidual₂ v a b s) s := by
  obtain ⟨d0,d1,d2⟩ := timePoly_derivatives v s
  obtain ⟨e0,e1,_⟩ := timePoly_derivatives a s
  obtain ⟨f0,f1,_⟩ := timePoly_derivatives b s
  constructor
  · convert (d1.add e0).add (d0.mul f0) using 1 <;> (try funext u) <;>
      simp only [prehistoryResidual,prehistoryResidual₁,Pi.add_apply,Pi.mul_apply] <;> ring
  · convert (((d2.add e1).add (d1.mul f0)).add (d0.mul f1)) using 1 <;>
      (try funext u) <;> simp only [prehistoryResidual₁,prehistoryResidual₂,Pi.add_apply,Pi.mul_apply] <;> ring

/-- At the joining time the produced body force and its first two time
derivatives match zero, with no smallness restriction on the spatial jets. -/
theorem prehistory_residual_matching {L : ℝ} (ψ : SmoothInput L) (x : ℝ) :
    let v := fun n => initialJet ψ n x
    let a := fun n => testKdV (initialJet ψ n) x
    let b := fun n => testDerivative (initialJet ψ n) x
    prehistoryResidual v a b 0 = 0 ∧ prehistoryResidual₁ v a b 0 = 0 ∧ prehistoryResidual₂ v a b 0 = 0 := by
  have h0 := initialJet_recurrence ψ 0 x
  have h1 := initialJet_recurrence ψ 1 x
  have h2 := initialJet_recurrence ψ 2 x
  simp [Fin.sum_univ_two,Fin.sum_univ_three,Nat.choose] at h0 h1 h2
  simp only [prehistoryResidual,prehistoryResidual₁,prehistoryResidual₂,timePoly,timePoly₁,timePoly₂]
  norm_num at * <;> constructor <;> first | assumption | constructor <;> linarith

end KdV
