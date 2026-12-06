module
public import KdV.Control.ClassicalLinearBound

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace KdV

noncomputable def forcedTimeRate (T : ℝ) {L : ℝ} (Y : Moment.ClassicalField L) (φ : SpaceTimeField)
    (t x : ℝ) := Y.dt t x * φ (t,x) + Y.val t x*dtField T φ t x

theorem forcedTimeRate_cont {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (Y : Moment.ClassicalField L)
    {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    ContinuousOn (Function.uncurry (forcedTimeRate T Y φ)) (Icc 0 T ×ˢ Icc 0 L) :=
  (Y.contT.continuousOn.mul hφ.1.continuousOn).add
    (Y.cont.continuousOn.mul (adjoint_first_partials hL hT hφ).1)

/-- After integrating in space, the right Neumann trace enters with a
minus sign on the right, hence a plus sign on the left of WeakIdentity. -/
theorem linear_spatial_green {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Moment.ClassicalField L) {φ : SpaceTimeField} (hφ : AdjointTest L T φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (left : Y.val t 0 = 0) (right : Y.val t L = 0)
    (q : ℝ → ℝ → ℝ) (hPDE : ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = q t x) :
    (∫ x, (Y.val t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) +
      q t x * φ (t,x)) ∂intervalMeasure L) =
    (∫ x, forcedTimeRate T Y φ t x ∂intervalMeasure L) - Y.dx t L * dxField L 1 φ t L := by
  let a := Y.val t
  let v := Y.dx t
  let a₂ := Y.dxx t
  let a₃ := Y.dxxx t
  let f := fun x => φ (t,x)
  let f₁ := dxField L 1 φ t
  let f₂ := dxField L 2 φ t
  let f₃ := dxField L 3 φ t
  let g := fun x => (v x+a₃ x)*f x + a x*(f₁ x+f₃ x)
  let flux := Moment.greenFlux a v a₂ f f₁ f₂
  have hc (h : ℝ → ℝ → ℝ) (ch : Continuous (Function.uncurry h)) : Continuous (h t) :=
    ch.comp (continuous_const.prodMk continuous_id)
  have ca := hc _ Y.cont
  have cv := Y.contX t
  have c₂ : ContinuousOn a₂ (Icc 0 L) := fun x hx =>
    ((Y.space t x (uIcc_of_le hL.le ▸ hx)).2.2.continuousAt).continuousWithinAt
  have ca₃ : ContinuousOn a₃ (Icc 0 L) := (Y.contXXX t).continuousOn
  have cf := (adjoint_spatial_slice hφ ht).continuousOn
  have c₁ := adjoint_spatial_cont hL hφ ht 1 (by decide)
  have cf₂ := adjoint_spatial_cont hL hφ ht 2 (by decide)
  have c₃ := adjoint_spatial_cont hL hφ ht 3 (by decide)
  have cg : ContinuousOn g (Icc 0 L) := ((cv.continuousOn.add ca₃).mul cf).add
    (ca.continuousOn.mul (c₁.add c₃))
  have ch : ContinuousOn flux (Icc 0 L) :=
    (((ca.continuousOn.mul cf).add (c₂.mul cf)).sub (cv.continuousOn.mul c₁)).add
      (ca.continuousOn.mul cf₂)
  have G : (∫ x in 0..L, g x) = flux L - flux 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le ch _ (cg.intervalIntegrable_of_Icc hL.le)
    intro x hx
    have hm := Ioo_subset_Icc_self hx
    have hy := Y.space t x (uIcc_of_le hL.le ▸ hm)
    have hdx (n : ℕ) (hn : n < 3) :=
      (adjoint_spatial_jet hL hφ ht n hn x hm).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have df : HasDerivAt f (f₁ x) x := by
      change HasDerivAt _ (iteratedDerivWithin 1 _ _ x) x
      rw [iteratedDerivWithin_one]
      exact (((adjoint_spatial_slice hφ ht).differentiableOn (by norm_num)) x hm).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    exact Moment.greenFlux_derivative hy.1 hy.2.1 hy.2.2 df (hdx 1 (by decide)) (hdx 2 (by decide))
  have er : flux L = -(v L*f₁ L) := by simp [flux,Moment.greenFlux,a,f,right,(hφ.2.2 t ht).2.1]
  have el : flux 0 = 0 := by simp [flux,Moment.greenFlux,a,f,f₁,left,(hφ.2.2 t ht).1,
    (hφ.2.2 t ht).2.2]
  have crate : ContinuousOn (forcedTimeRate T Y φ t) (Icc 0 L) :=
    (forcedTimeRate_cont hL hT Y hφ).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  rw [integral_intervalMeasure hL.le,integral_intervalMeasure hL.le]
  calc
    _ = ∫ x in 0..L, (forcedTimeRate T Y φ t x + g x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [forcedTimeRate,g,a,v,a₃,f,f₁,f₃]
      linear_combination -(φ (t,x)) * hPDE x hx
    _ = _ := by rw [intervalIntegral.integral_add (crate.intervalIntegrable_of_Icc hL.le)
      (cg.intervalIntegrable_of_Icc hL.le),G,er,el]; ring

/-- Time integration of the product yφ. Fubini is used only for a density
continuous on the closed spacetime rectangle. -/
theorem linear_temporal_green {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Moment.ClassicalField L) {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    (∫ t, ∫ x, forcedTimeRate T Y φ t x ∂intervalMeasure L ∂intervalMeasure T) =
      -(∫ x, Y.val 0 x * φ (0,x) ∂intervalMeasure L) := by
  let R := forcedTimeRate T Y φ
  have hc := forcedTimeRate_cont hL hT Y hφ
  have hi : Integrable (Function.uncurry R) ((intervalMeasure T).prod (intervalMeasure L)) := by
    rw [intervalMeasure, intervalMeasure, Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩)
  rw [integral_integral_swap hi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  have hx' := Ioo_subset_Icc_self hx
  have cr : ContinuousOn (fun t => R t x) (Icc 0 T) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx'⟩)
  have cf : ContinuousOn (fun t => Y.val t x * φ (t,x)) (Icc 0 T) :=
    (Y.cont.continuousOn.mul hφ.1.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx'⟩)
  rw [integral_intervalMeasure hT.le]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => Y.val t x * φ (t,x))
    (f' := fun t => R t x) hT.le cf (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      exact (Y.time t x (uIcc_of_le hL.le ▸ hx')).mul ((adjoint_time_jet hφ ht' hx').hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (cr.intervalIntegrable_of_Icc hT.le)
  simpa only [R,hφ.2.1 x hx',mul_zero,zero_sub] using H


/-- Classical forced solutions satisfy all the weak tests, for the given
Bochner equivalence classes of the interior force and control. -/
theorem classical_forcedWeak {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Moment.ClassicalField L) (hX : Continuous (Function.uncurry Y.dx))
    (q : ℝ → ℝ → ℝ)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = q t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0)
    (y₀ : IntervalL2 L) (u : IntervalL2 T) (src : KdVForcing L T) (state : ℝ → IntervalL2 L)
    (initial : ⇑y₀ =ᵐ[intervalMeasure L] Y.val 0)
    (control : ⇑u =ᵐ[intervalMeasure T] fun t => Y.dx t L)
    (hq : ∀ᵐ t ∂intervalMeasure T, ⇑(src t) =ᵐ[intervalMeasure L] q t)
    (hv : ∀ t ∈ Icc 0 T, ⇑(state t) =ᵐ[intervalMeasure L] Y.val t) :
    ForcedWeak L T (y₀,u) src state := by
  intro φ hφ
  let R := forcedTimeRate T Y φ
  let F := fun t => ∫ x, R t x ∂intervalMeasure L
  let D := fun t => Y.dx t L * dxField L 1 φ t L
  have hF : Integrable F (intervalMeasure T) := by
    apply Integrable.integral_prod_left (f := Function.uncurry R)
    rw [intervalMeasure,intervalMeasure,Measure.prod_restrict]
    exact ((forcedTimeRate_cont hL hT Y hφ).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  have hD : Integrable D (intervalMeasure T) := by
    have hbd := (adjoint_first_partials hL hT hφ).2.comp
      (continuous_id.prodMk (continuous_const (y := L))).continuousOn
      (show MapsTo (fun s : ℝ => (s,L)) (Icc 0 T) (Icc 0 T ×ˢ Icc 0 L) from
        fun _ h => ⟨h,hL.le,le_rfl⟩)
    have hY : Continuous (fun t => Y.dx t L) := hX.comp (continuous_id.prodMk continuous_const)
    exact ((hY.continuousOn.mul hbd).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h0 : (∫ x, y₀ x * φ (0,x) ∂intervalMeasure L) =
      ∫ x, Y.val 0 x * φ (0,x) ∂intervalMeasure L := by
    apply integral_congr_ae
    filter_upwards [initial] with x hx
    rw [hx]
  have hc : (∫ t, u t * dxField L 1 φ t L ∂intervalMeasure T) = ∫ t, D t ∂intervalMeasure T := by
    apply integral_congr_ae
    filter_upwards [control] with t ht
    rw [ht]
  have hsp : (∫ t, ∫ x, state t x * (dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x) +
      src t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
      ∫ t, (F t-D t) ∂intervalMeasure T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hq] with t hti htq
    have ht := Ioo_subset_Icc_self hti
    refine Eq.trans (integral_congr_ae ?_) (linear_spatial_green hL hT Y hφ ht (bc t ht).1 (bc t ht).2 q (hpde t ht))
    filter_upwards [hv t ht,htq] with x hy hg
    rw [hy,hg]
  rw [h0,hc,hsp,integral_sub hF hD]
  have htime := linear_temporal_green hL hT Y hφ
  change (∫ t, F t ∂intervalMeasure T) = _ at htime
  rw [htime]
  ring


end KdV
