module
public import KdV.Lift.ProfileEquation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace KdV.Lift

open Set
private abbrev Pair := ℝ × ℝ
private abbrev Endo := Pair →L[ℝ] Pair

private noncomputable def V₀ : Endo := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
private noncomputable def V₁ : Endo :=
  (0 : Pair →L[ℝ] ℝ).prod ((-(1/6 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- A spatial Lax solution and its genuine time derivative, with both
spatial ODEs and the given time-dependent left Cauchy data. -/
theorem spatial_lax_family {L : ℝ} (hL : 0 ≤ L) (y yt : ℝ → ℝ → ℝ)
    (hy : Continuous (Function.uncurry y)) (hyt : Continuous (Function.uncurry yt))
    (dy : ∀ t x, HasDerivAt (fun s => y s x) (yt t x) t)
    (p : ℝ → ℝ×ℝ) (hp : ContDiff ℝ 1 p) :
    ∃ U W : ℝ → Profile L (ℝ×ℝ), ContDiff ℝ 1 U ∧ Continuous W ∧
      (∀ t, HasDerivAt U (W t) t) ∧
      (∀ t, U t ⟨0,le_rfl,hL⟩ = p t ∧ W t ⟨0,le_rfl,hL⟩ = deriv p t) ∧
      (∀ t (x : Icc 0 L),
        HasDerivWithinAt (extendProfile hL (U t))
          ((U t x).2,(1-(U t x).1/6)*y t x) (Icc 0 L) x ∧
        HasDerivWithinAt (extendProfile hL (W t))
          ((W t x).2,(1-(U t x).1/6)*yt t x-(W t x).1*y t x/6) (Icc 0 L) x) := by
  have hslice (t : ℝ) : Continuous (fun x : Icc 0 L => y t x) :=
    hy.comp (continuous_const.prodMk continuous_subtype_val)
  have htslice (t : ℝ) : Continuous (fun x : Icc 0 L => yt t x) :=
    hyt.comp (continuous_const.prodMk continuous_subtype_val)
  let A (t : ℝ) : Profile L Endo :=
    ⟨fun x => V₀ + y t x • V₁, continuous_const.add ((hslice t).smul continuous_const)⟩
  let Aₜ (t : ℝ) : Profile L Endo :=
    ⟨fun x => yt t x • V₁,(htslice t).smul continuous_const⟩
  let B (t : ℝ) : Profile L Pair := ⟨fun x => (0,y t x),continuous_const.prodMk (hslice t)⟩
  let Bₜ (t : ℝ) : Profile L Pair := ⟨fun x => (0,yt t x),continuous_const.prodMk (htslice t)⟩
  have hc : Continuous (fun q : ℝ × Icc 0 L => yt q.1 q.2) :=
    hyt.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hAₜ : Continuous (fun q : ℝ × Icc 0 L => Aₜ q.1 q.2) := hc.smul continuous_const
  have hBₜ : Continuous (fun q : ℝ × Icc 0 L => Bₜ q.1 q.2) := continuous_const.prodMk hc
  have dA (t) : HasDerivAt A (Aₜ t) t := by
    refine profile_hasDerivAt _ _ _ hAₜ ?_
    intro s x
    simpa [A,Aₜ] using ((dy s x).smul_const V₁).const_add V₀
  have dB (t) : HasDerivAt B (Bₜ t) t := profile_hasDerivAt _ _ _ hBₜ
    (fun s x => (hasDerivAt_const s (0:ℝ)).prodMk (dy s x))
  have deA : deriv A = Aₜ := funext fun t =>
    HasDerivAt.deriv (𝕜 := ℝ) (F := Profile L Endo) (f := A) (f' := Aₜ t) (x := t) (dA t)
  have deB : deriv B = Bₜ := funext fun t => (dB t).deriv
  have hA : ContDiff ℝ 1 A := contDiff_one_iff_deriv.mpr
    ⟨fun t => (dA t).differentiableAt, deA ▸ ContinuousMap.continuous_of_continuous_uncurry _ hAₜ⟩
  have hB : ContDiff ℝ 1 B := contDiff_one_iff_deriv.mpr
    ⟨fun t => (dB t).differentiableAt, deB ▸ ContinuousMap.continuous_of_continuous_uncurry _ hBₜ⟩
  obtain ⟨U,W,hU,hW,hdt,h₀,hx⟩ := affine_profile_equations hL A B p hA hB hp
  refine ⟨U,W,hU,hW,hdt,h₀,?_⟩
  intro t x
  obtain ⟨du,dw⟩ := hx t x
  rw [deA,deB] at dw
  constructor
  · convert du using 1
    ext <;> simp [A,B,V₀,V₁]
    ring
  · convert dw using 1
    ext <;> simp [A,Aₜ,Bₜ,V₀,V₁]
    ring

end KdV.Lift
