import KdV

noncomputable section
open Set MeasureTheory
open scoped Distributions
namespace V37Audit

abbrev mu (b : ℝ) := (volume : Measure ℝ).restrict (Ioo 0 b)
abbrev State (b : ℝ) := Lp ℝ 2 (mu b)
abbrev Test (b : ℝ) := 𝓓((⟨Ioo 0 b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ), ℝ)

-- Written from v37's energy class and Nguyen Definition 3.1, rather than
-- accepting the project's names for solutions, tests or differential operators.
def NaturalEnergy (L T : ℝ) (initial : State L) (u : State T)
    (y : ℝ → State L) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ MemLp y 2 (mu T) ∧
  ∃ p : ℝ → State L, MemLp p 2 (mu T) ∧
    (∀ᵐ t ∂mu T, ∀ χ : Test L,
      (∫ x, deriv χ x * y t x ∂mu L) = -(∫ x, χ x * p t x ∂mu L)) ∧
    ∀ φ : ℝ × ℝ → ℝ,
      (ContDiffOn ℝ 3 φ (Icc 0 T ×ˢ Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, φ (T,x) = 0) ∧
        ∀ t ∈ Icc 0 T, φ (t,0) = 0 ∧ φ (t,L) = 0 ∧
          iteratedDerivWithin 1 (fun x => φ (t,x)) (Icc 0 L) 0 = 0) →
      (∫ x, initial x * φ (0,x) ∂mu L) +
      (∫ t, u t * iteratedDerivWithin 1 (fun x => φ (t,x)) (Icc 0 L) L ∂mu T) +
      (∫ t, ∫ x, y t x *
        (derivWithin (fun s => φ (s,x)) (Icc 0 T) t +
          iteratedDerivWithin 1 (fun s => φ (t,s)) (Icc 0 L) x +
          iteratedDerivWithin 3 (fun s => φ (t,s)) (Icc 0 L) x) -
        y t x * p t x * φ (t,x) ∂mu L ∂mu T) = 0

theorem natural_iff_project (L T : ℝ) (initial : State L) (u : State T) (y : ℝ → State L) :
    NaturalEnergy L T initial u y ↔ KdV.NguyenSolution (initial,u) y := Iff.rfl

theorem statement (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hmod : (2*k+l)%3 ≠ 0) :
    let L := 2*Real.pi*Real.sqrt (((k:ℝ)^2+(k:ℝ)*(l:ℝ)+(l:ℝ)^2)/3)
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧
      ∃ ψ : Test L, (KdV.smooth_memLp ψ).toLp ≠ 0 ∧
        ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r →
          ∀ u : State T, ‖u‖ < η →
            (∃ y, NaturalEnergy L T (ρ • (KdV.smooth_memLp ψ).toLp) u y) ∧
            ∀ y, NaturalEnergy L T (ρ • (KdV.smooth_memLp ψ).toLp) u y → c*ρ ≤ ‖y T‖ := by
  exact KdV.paper_obstruction_nguyen _ ⟨k,l,hk,hl,hmod,by
    simp [KdV.Spectrum.length,KdV.Spectrum.form]⟩

theorem admissible_length : KdV.Critical (KdV.Spectrum.length 1 2) := by
  exact ⟨1,2,by norm_num,by norm_num,by norm_num,rfl⟩

theorem right_neumann_test (L T : ℝ) (hL : 0 < L) (hT : 0 < T) :
    ∃ φ : ℝ × ℝ → ℝ, KdV.AdjointTest L T φ ∧ KdV.dxField L 1 φ 0 L ≠ 0 := by
  let φ : ℝ × ℝ → ℝ := fun p => (T-p.1)*p.2^2*(p.2-L)
  have dx (t x : ℝ) (hx : x ∈ Icc 0 L) :
      KdV.dxField L 1 φ t x = (T-t)*(3*x^2-2*L*x) := by
    have d : HasDerivAt (fun x : ℝ => (T-t)*x^2*(x-L))
        ((T-t)*(3*x^2-2*L*x)) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (T-t)).mul ((hasDerivAt_id x).sub_const L) using 1
      · ext ξ; simp
      · simp; ring
    simpa only [KdV.dxField,iteratedDerivWithin_one,φ] using
      d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)
  refine ⟨φ,⟨?_,?_,?_⟩,?_⟩
  · dsimp [φ]; fun_prop
  · intro x _; simp [φ]
  · intro t _
    exact ⟨by simp [φ],by simp [φ],by rw [dx t 0 (left_mem_Icc.mpr hL.le)]; ring⟩
  · rw [dx 0 L (right_mem_Icc.mpr hL.le)]
    have : 0 < (T-0)*(3*L^2-2*L*L) := by nlinarith [sq_pos_of_pos hL]
    exact this.ne'

theorem actual_nonzero_solution :
    ∃ T ρ : ℝ, 0 < T ∧ 0 < ρ ∧ ∃ initial : State (KdV.Spectrum.length 1 2),
      initial ≠ 0 ∧ ∃ y,
        NaturalEnergy (KdV.Spectrum.length 1 2) T initial (0 : State T) y ∧ 0 < ‖y T‖ := by
  obtain ⟨T₀,η,r,c,hT,hη,hr,hc,ψ,hψ,H⟩ :=
    KdV.paper_obstruction_nguyen _ admissible_length
  let T := T₀/2
  let ρ := r/2
  have ht : 0 < T ∧ T ≤ T₀ := by dsimp [T]; constructor <;> linarith
  have hp : 0 < ρ ∧ ρ < r := by dsimp [ρ]; constructor <;> linarith
  have hu : ‖(0 : State T)‖ < η := by simpa using hη
  obtain ⟨⟨y,hy⟩,bound⟩ := H T ht.1 ht.2 ρ hp.1 hp.2 0 hu
  refine ⟨T,ρ,ht.1,hp.1,ρ • KdV.testState ψ,?_,y,hy,?_⟩
  · exact smul_ne_zero hp.1.ne' hψ
  · exact (mul_pos hc hp.1).trans_le (bound y hy)

end V37Audit

#print axioms V37Audit.statement
#print axioms V37Audit.admissible_length
#print axioms V37Audit.right_neumann_test
#print axioms V37Audit.actual_nonzero_solution
