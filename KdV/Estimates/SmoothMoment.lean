module

public import KdV.Estimates.InitialSpatial
public import KdV.Estimates.ModeWeights
public import KdV.Estimates.Monotone

@[expose] public section
noncomputable section

open Set MeasureTheory intervalIntegral
open scoped ContDiff InnerProductSpace
namespace KdV.Estimates

theorem spatialL2_eq_norm {L : ℝ} (hL : 0 ≤ L) (v : IntervalL2 L) {f : ℝ → ℝ}
    (hf : f =ᵐ[intervalMeasure L] v) : spatialL2 L f = ‖v‖ := by
  have h : (spatialL2 L f)^2 = ‖v‖^2 := by
    rw [spatialL2_sq hL,integral_of_le hL,integral_Ioc_eq_integral_Ioo,
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hf] with x hx
    simp [hx,pow_two]
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp h

/-- The two Lax equations, the initial profile and terminal Cauchy data on the true cylinder. -/
structure LiftData {L : ℝ} (S : ModeSetup L) (T ρ : ℝ)
    (Z : Moment.ClassicalField L) (y : ℝ → ℝ → ℝ) : Prop where
  continuous_y : ∀ t ∈ Icc 0 T, Continuous (y t)
  evolution : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L,
    Z.dt t x + Z.dx t x + Z.dxxx t x = -(y t x * Z.dx t x/2)
  spatial : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Z.dxx t x = (1-Z.val t x/6)*y t x
  dirichlet : ∀ t ∈ Icc 0 T, y t 0 = 0 ∧ y t L = 0
  initial : ∀ x ∈ uIcc 0 L, y 0 x = ρ*S.direction x
  terminal : Z.val T 0 = 0 ∧ Z.dx T 0 = 0

set_option maxHeartbeats 1000000 in
/-- A single r, δ, C for all smooth trajectories. The supplied data comprise only the
classical lift and smallness of the actual energy solution. -/
theorem smooth_moment {L : ℝ} (hL : 0 < L) (S : ModeSetup L) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧ ∀ T ∈ Icc 0 S.T₀,
      ∀ ρ ∈ Ioo 0 r, ∀ (Z : Moment.ClassicalField L) (y : ℝ → ℝ → ℝ),
      LiftData S T ρ Z y → (∀ t ∈ Icc 0 T, spatialL2 L (y t) ≤ δ) →
      ∃ J dJ : ℝ → ℝ, ContinuousOn J (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt J (dJ t) t) ∧
        (∀ t ∈ Ioo 0 T, 0 ≤ dJ t) ∧ 5*ρ ≤ J 0 ∧ J T ≤ C*spatialL2 L (y T) := by
  obtain ⟨c,hc,hAff⟩ := S.affine_coercive hL
  obtain ⟨M,hM,hbnd⟩ := S.weight_bound
  let K := 2*M
  let E := initialLoss L c K S.direction
  let A := 2*E+(spatialL2 L (fun x => S.direction x*S.mode 0 x))^2/(2*(c/4))
  let B := K*(Real.sqrt L/L+2*Real.sqrt L)
  let G := L*Real.sqrt L
  have close (F : ℝ → ℝ) (b : ℝ) (hF : ContinuousAt F 0) (h : F 0 < b) :
      ∀ᶠ d in nhds (0:ℝ), F d < b :=
    hF.eventually_lt (g := fun _ => b) continuousAt_const h
  have hr₁ := close (fun x => 2*E*x^2) ((c/4)/2) (by fun_prop) (by simp; positivity)
  have hr₂ := close (fun x => A*x) 1 (by fun_prop) (by simp)
  obtain ⟨r,hr,hrall⟩ := Metric.eventually_nhds_iff.mp (hr₁.and hr₂)
  have he₁ := close (fun x => B*x) (3/L) (by fun_prop) (by simp; positivity)
  have he₂ := close (fun x => G*x) (1/2) (by fun_prop) (by norm_num)
  obtain ⟨ε,hε,hεall⟩ := Metric.eventually_nhds_iff.mp (he₁.and he₂)
  let C := 4*(6*M*L)*G
  refine ⟨r, ε/2,C,hr,by positivity,by dsimp [C,G]; positivity,?_⟩
  intro T hT ρ hρ Z y data hstate
  have t0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.1⟩
  have tT : T ∈ Icc 0 T := ⟨hT.1,le_rfl⟩
  have ts {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ Icc 0 S.T₀ := ⟨ht.1,ht.2.trans hT.2⟩
  have hsmall {t : ℝ} (ht : t ∈ Icc 0 T) :
      B*spatialL2 L (y t) ≤ 3/L ∧ G*spatialL2 L (y t) ≤ 1/2 := by
    have hdist : dist (spatialL2 L (y t)) 0 < ε := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ spatialL2 L (y t) from Real.sqrt_nonneg _)]
      linarith [hstate t ht]
    exact ⟨(hεall hdist).1.le,(hεall hdist).2.le⟩
  have hrho := hrall (show dist ρ 0 < r by simpa [Real.dist_eq,abs_of_pos hρ.1] using hρ.2)
  let H := S.curvatureField
  let J := fun t => moment L (Z.val t) (H.val t) (Moment.weight L t)
  let bd := fun t => Moment.boundary L t L (Z.val t L) (Z.dx t L) (H.val t L)-
    Moment.boundary L t 0 (Z.val t 0) (Z.dx t 0) (H.val t 0)
  let err := fun t => ∫ x in 0..L, (Moment.weight L t x-H.val t x)*Z.val t x*y t x*Z.dx t x
  let dJ := fun t => (3/L)*(spatialH1 L (Z.val t) (Z.dx t))^2+bd t+err t
  have hzc (t : ℝ) : Continuous (Z.val t) := Z.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  have hhc (t : ℝ) : Continuous (H.val t) := H.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  have hwc (t : ℝ) : Continuous (Moment.weight L t) := by unfold Moment.weight; fun_prop
  have hz₂c (t : ℝ) : ContinuousOn (Z.dxx t) (uIcc 0 L) :=
    fun x hx => (Z.space t x hx).2.2.continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt J (dJ t) t := by
    have h := Moment.paper_moment_derivative Z H (y t) (data.continuous_y t ht)
      (data.evolution t ht) (data.spatial t ht) (fun _ _ => by dsimp [H,ModeSetup.curvatureField]; ring)
      (fun e he => by
        have hin : e ∈ uIcc 0 L := he.elim (fun h => h ▸ left_mem_uIcc) (fun h => h ▸ right_mem_uIcc)
        have hd0 : y t e = 0 := he.elim (fun h => h ▸ (data.dirichlet t ht).1)
          (fun h => h ▸ (data.dirichlet t ht).2)
        have htr := S.isMode.fluxTraces t e he
        exact ⟨by rw [data.spatial t ht e hin,hd0,mul_zero],htr.1,eq_neg_of_add_eq_zero_right htr.2⟩)
    have hbulk : (∫ x in 0..L, 3*(1/L)*((Z.val t x)^2+(Z.dx t x)^2)) =
        (3/L)*(spatialH1 L (Z.val t) (Z.dx t))^2 := by
      have hzsq : IntervalIntegrable (fun x => (Z.val t x)^2) volume 0 L :=
        ((hzc t).pow 2).intervalIntegrable _ _
      have hgsq : IntervalIntegrable (fun x => (Z.dx t x)^2) volume 0 L :=
        ((Z.contX t).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,integral_add hzsq hgsq,spatialH1,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),spatialL2_sq hL.le,spatialL2_sq hL.le]
      ring
    rw [hbulk] at h; exact h
  refine ⟨J,dJ, fun t ht => (hder t ht).continuousAt.continuousWithinAt,
    fun t ht => hder t (by exact ⟨ht.1.le,ht.2.le⟩),?_,?_,?_⟩
  · intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    apply moment_derivative_nonneg (hE := sq_nonneg _) (hB := S.boundary_pair_nonneg (ts ht') ..)
      (K := B) (Y := spatialL2 L (y t)) (hsmall := (hsmall ht').1) (hJ := rfl)
    apply (abs_le.mp (cubic_error hL ((hwc t).sub (hhc t)).continuousOn
      (data.continuous_y t ht').continuousOn (fun x hx => (Z.space t x (uIcc_of_le hL.le ▸ hx)).1)
      (Z.contX t).continuousOn (M := K) (fun x hx => ?_))).1
    have h := hbnd t (ts ht') x hx
    exact (abs_sub (Moment.weight L t x) (S.jet 2 t x)).trans (by dsimp [K]; linarith [h.1,h.2])
  · apply initial_spatial hL hc hρ.1.le (θ := S.mode 0) (θ₁ := deriv (S.mode 0))
      (g := Z.dx 0) (d := Z.dxx 0) (ψ := S.direction) (K := K) (θ₂ := S.jet 2 0)
    · intro x _
      have h := S.jet_x 0 0 x
      change HasDerivAt (iteratedDeriv 0 (S.mode 0)) (iteratedDeriv 1 (S.mode 0) x) x at h
      simpa only [iteratedDeriv_zero,iteratedDeriv_one] using h
    · intro x _
      have h := S.jet_x 1 0 x
      change HasDerivAt (iteratedDeriv 1 (S.mode 0)) (iteratedDeriv 2 (S.mode 0) x) x at h
      simpa only [iteratedDeriv_one] using h
    · exact (hhc 0).continuousOn
    · exact (hwc 0).continuousOn
    · intro x hx; exact (Z.space 0 x hx).1
    · intro x hx; exact (Z.space 0 x hx).2.1
    · exact hz₂c 0
    · exact S.direction.contDiff.continuous.continuousOn
    · exact (S.isMode.dirichlet 0).1
    · exact (S.isMode.dirichlet 0).2
    · exact (S.isMode.neumann 0).1
    · exact (S.isMode.neumann 0).2
    · intro x hx; rw [data.spatial 0 t0 x hx,data.initial x hx]; ring
    · exact S.normalized
    · intro x hx
      have h := hbnd 0 (ts t0) x hx
      have h' := abs_sub (S.jet 2 0 x/2) (Moment.weight L 0 x)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h'
      exact h'.trans (by dsimp [K]; linarith [h.1,h.2])
    · exact hAff
    · exact hrho.1.le
    · exact hrho.2.le
  · apply terminal_spatial hL (g := Z.dx T) (g₂ := Z.dxx T) (y := y T)
    · intro x hx; exact (Z.space T x (uIcc_of_le hL.le ▸ hx)).1
    · intro x hx; exact (Z.space T x (uIcc_of_le hL.le ▸ hx)).2.1
    · exact uIcc_of_le hL.le ▸ hz₂c T
    · exact (data.continuous_y T tT).continuousOn
    · exact (hhc T).continuousOn
    · exact (hwc T).continuousOn
    · intro x hx; exact data.spatial T tT x (uIcc_of_le hL.le ▸ hx)
    · exact data.terminal.1
    · exact data.terminal.2
    · intro x hx; exact (hbnd T hT x hx).1
    · intro x hx; exact (hbnd T hT x hx).2
    · exact (hsmall tT).2

end KdV.Estimates
