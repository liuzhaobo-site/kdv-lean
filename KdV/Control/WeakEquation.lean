module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import KdV.Control.Spaces

@[expose] public section

open Set MeasureTheory

namespace KdV

/-- In one space dimension an H¹₀ slice has an absolutely continuous
representative given by integrating its L² gradient from the left end.
Zero integral of the gradient imposes the right Dirichlet trace. -/
def DirichletSlice (L : ℝ) (value grad : IntervalL2 L) : Prop :=
  (∀ᵐ x ∂intervalMeasure L, value x = ∫ s in (0:ℝ)..x, grad s) ∧
  (∫ s in (0:ℝ)..L, grad s) = 0

abbrev SpaceTimeField := ℝ × ℝ → ℝ
noncomputable def dtField (T : ℝ) (φ : SpaceTimeField) (t x : ℝ) :=
  derivWithin (fun r => φ (r,x)) (Icc 0 T) t
noncomputable def dxField (L : ℝ) (n : ℕ) (φ : SpaceTimeField) (t x : ℝ) :=
  iteratedDerivWithin n (fun s => φ (t,s)) (Icc 0 L) x

/-- C³ on the closed spacetime rectangle, with one-sided derivatives on its boundary. -/
def AdjointTest (L T : ℝ) (φ : SpaceTimeField) : Prop :=
  ContDiffOn ℝ 3 φ (Icc 0 T ×ˢ Icc 0 L) ∧ (∀ x ∈ Icc 0 L, φ (T,x) = 0) ∧
  ∀ t ∈ Icc 0 T, φ (t,0) = 0 ∧ φ (t,L) = 0 ∧ dxField L 1 φ t 0 = 0

/-- Nguyen (v2), (3.14), with h₁=h₂=0, h₃=u and source = −y yₓ. -/
def WeakIdentity (L T : ℝ) (y₀ : IntervalL2 L) (u : IntervalL2 T)
    (y grad : ℝ → IntervalL2 L) : Prop :=
  ∀ φ, AdjointTest L T φ →
    (∫ x, y₀ x * φ (0,x) ∂intervalMeasure L) +
    (∫ t, u t * dxField L 1 φ t L ∂intervalMeasure T) +
    (∫ t, ∫ x, y t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) -
          y t x * grad t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) = 0

def EnergySolution (L T : ℝ) (y₀ : IntervalL2 L) (u : IntervalL2 T)
    (y : ℝ → IntervalL2 L) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ y 0 = y₀ ∧ MemLp y 2 (intervalMeasure T) ∧
  ∃ grad : ℝ → IntervalL2 L, MemLp grad 2 (intervalMeasure T) ∧
    (∀ᵐ t ∂intervalMeasure T, DirichletSlice L (y t) (grad t)) ∧
    WeakIdentity L T y₀ u y grad

end KdV
