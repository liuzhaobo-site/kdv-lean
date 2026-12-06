module
public import KdV.Control.AdjointDerivatives
public import KdV.Control.ClassicalProfiles
public import KdV.Moment.Green
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace KdV
open MeasureTheory Set

theorem integral_intervalMeasure {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    (∫ x, f x ∂intervalMeasure L) = ∫ x in 0..L, f x := by
  rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]

noncomputable def testTimeRate {L T : ℝ} (Y : Lift.ClassicalSource L T) (φ : SpaceTimeField)
    (t x : ℝ) := Y.yt t x * φ (t,x) + Y.y t x*dtField T φ t x

theorem testTimeRate_cont {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (Y : Lift.ClassicalSource L T)
    {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    ContinuousOn (Function.uncurry (testTimeRate Y φ)) (Icc 0 T ×ˢ Icc 0 L) :=
  (Y.contT.continuousOn.mul hφ.1.continuousOn).add
    (Y.contY.continuousOn.mul (adjoint_first_partials hL hT hφ).1)

/-- After integrating in space, the right Neumann trace enters with a
minus sign on the right, hence a plus sign on the left of WeakIdentity. -/
theorem classical_spatial_green {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Lift.ClassicalSource L T) {φ : SpaceTimeField} (hφ : AdjointTest L T φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (right : Y.y t L = 0) :
    (∫ x, (Y.y t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) -
      Y.y t x * Y.y₁ t x * φ (t,x)) ∂intervalMeasure L) =
    (∫ x, testTimeRate Y φ t x ∂intervalMeasure L) - Y.y₁ t L * dxField L 1 φ t L := by
  let a := Y.y t
  let v := Y.y₁ t
  let a₂ := Y.y₂ t
  let a₃ := Y.y₃ t
  let f := fun x => φ (t,x)
  let f₁ := dxField L 1 φ t
  let f₂ := dxField L 2 φ t
  let f₃ := dxField L 3 φ t
  let g := fun x => (v x+a₃ x)*f x + a x*(f₁ x+f₃ x)
  let flux := Moment.greenFlux a v a₂ f f₁ f₂
  have hc (h : ℝ → ℝ → ℝ) (ch : Continuous (Function.uncurry h)) : Continuous (h t) :=
    ch.comp (continuous_const.prodMk continuous_id)
  have ca := hc _ Y.contY
  have cv := hc _ Y.contX
  have c₂ := hc _ Y.contXX
  have ca₃ : ContinuousOn a₃ (Icc 0 L) := by
    apply (((hc _ Y.contT).neg.sub cv).sub (ca.mul cv)).continuousOn.congr
    intro x hx
    exact eq_of_sub_eq_zero (by dsimp [a₃]; linarith [Y.kdv t ht x hx])
  have cf := (adjoint_spatial_slice hφ ht).continuousOn
  have c₁ := adjoint_spatial_cont hL hφ ht 1 (by decide)
  have cf₂ := adjoint_spatial_cont hL hφ ht 2 (by decide)
  have c₃ := adjoint_spatial_cont hL hφ ht 3 (by decide)
  have cg : ContinuousOn g (Icc 0 L) := ((cv.continuousOn.add ca₃).mul cf).add
    (ca.continuousOn.mul (c₁.add c₃))
  have ch : ContinuousOn flux (Icc 0 L) :=
    (((ca.continuousOn.mul cf).add (c₂.continuousOn.mul cf)).sub (cv.continuousOn.mul c₁)).add
      (ca.continuousOn.mul cf₂)
  have G : (∫ x in 0..L, g x) = flux L - flux 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le ch _ (cg.intervalIntegrable_of_Icc hL.le)
    intro x hx
    have hm := Ioo_subset_Icc_self hx
    have hy := Y.space t x hm
    have hdx (n : ℕ) (hn : n < 3) :=
      (adjoint_spatial_jet hL hφ ht n hn x hm).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have df : HasDerivAt f (f₁ x) x := by
      change HasDerivAt _ (iteratedDerivWithin 1 _ _ x) x
      rw [iteratedDerivWithin_one]
      exact (((adjoint_spatial_slice hφ ht).differentiableOn (by norm_num)) x hm).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    exact Moment.greenFlux_derivative hy.1 hy.2.1 hy.2.2 df (hdx 1 (by decide)) (hdx 2 (by decide))
  have er : flux L = -(v L*f₁ L) := by simp [flux,Moment.greenFlux,a,f,right,(hφ.2.2 t ht).2.1]
  have el : flux 0 = 0 := by simp [flux,Moment.greenFlux,a,f,f₁,Y.left t ht,(hφ.2.2 t ht).1,
    (hφ.2.2 t ht).2.2]
  have crate : ContinuousOn (testTimeRate Y φ t) (Icc 0 L) :=
    (testTimeRate_cont hL hT Y hφ).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  rw [integral_intervalMeasure hL.le,integral_intervalMeasure hL.le]
  calc
    _ = ∫ x in 0..L, (testTimeRate Y φ t x + g x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [testTimeRate,g,a,v,a₃,f,f₁,f₃]
      linear_combination -(φ (t,x)) * Y.kdv t ht x (uIcc_of_le hL.le ▸ hx)
    _ = _ := by rw [intervalIntegral.integral_add (crate.intervalIntegrable_of_Icc hL.le)
      (cg.intervalIntegrable_of_Icc hL.le),G,er,el]; ring

/-- Time integration of the product yφ. Fubini is used only for a density
continuous on the closed spacetime rectangle. -/
theorem classical_temporal_green {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Lift.ClassicalSource L T) {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    (∫ t, ∫ x, testTimeRate Y φ t x ∂intervalMeasure L ∂intervalMeasure T) =
      -(∫ x, Y.y 0 x * φ (0,x) ∂intervalMeasure L) := by
  let R := testTimeRate Y φ
  have hc := testTimeRate_cont hL hT Y hφ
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
  have cf : ContinuousOn (fun t => Y.y t x * φ (t,x)) (Icc 0 T) :=
    (Y.contY.continuousOn.mul hφ.1.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx'⟩)
  rw [integral_intervalMeasure hT.le]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => Y.y t x * φ (t,x))
    (f' := fun t => R t x) hT.le cf (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      exact (Y.time t x).mul ((adjoint_time_jet hφ ht' hx').hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (cr.intervalIntegrable_of_Icc hT.le)
  simpa only [R,hφ.2.1 x hx',mul_zero,zero_sub] using H

end KdV
