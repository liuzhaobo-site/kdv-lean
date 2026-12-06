module
public import KdV.Control.ClassicalGreen

@[expose] public section
namespace KdV
open MeasureTheory Set

/-- A classical KdV source with right Dirichlet trace zero and the given
initial and Neumann data is a solution of the project's exact energy weak
formulation. The equality holds for every admissible C³ rectangle test. -/
theorem classical_energy_solution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : Lift.ClassicalSource L T) (right : ∀ t ∈ Icc 0 T, Y.y t L = 0)
    (y₀ : IntervalL2 L) (u : IntervalL2 T)
    (initial : ⇑y₀ =ᵐ[intervalMeasure L] Y.y 0)
    (control : ⇑u =ᵐ[intervalMeasure T] fun t => Y.y₁ t L) :
    EnergySolution L T y₀ u (fieldState hL.le Y.y Y.contY) := by
  let state := fieldState hL.le Y.y Y.contY
  let grad := fieldState hL.le Y.y₁ Y.contX
  have cs := fieldState_continuous hL.le _ Y.contY
  have cg := fieldState_continuous hL.le _ Y.contX
  have dirichlet : ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (state t) (grad t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact classical_dirichlet_slice hL Y (Ioo_subset_Icc_self ht) (right t (Ioo_subset_Icc_self ht))
  refine ⟨cs.continuousOn,Lp.ext ((fieldState_ae hL.le _ Y.contY 0).trans initial.symm),
    continuous_memLp_segment cs,grad,continuous_memLp_segment cg,dirichlet,?_⟩
  intro φ hφ
  let R := testTimeRate Y φ
  let F := fun t => ∫ x, R t x ∂intervalMeasure L
  let D := fun t => Y.y₁ t L * dxField L 1 φ t L
  have hF : Integrable F (intervalMeasure T) := by
    apply Integrable.integral_prod_left (f := Function.uncurry R)
    rw [intervalMeasure,intervalMeasure,Measure.prod_restrict]
    exact ((testTimeRate_cont hL hT Y hφ).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  have hD : Integrable D (intervalMeasure T) := by
    have hbd := (adjoint_first_partials hL hT hφ).2.comp
      (continuous_id.prodMk (continuous_const (y := L))).continuousOn
      (show MapsTo (fun s : ℝ => (s,L)) (Icc 0 T) (Icc 0 T ×ˢ Icc 0 L) from
        fun _ h => ⟨h,hL.le,le_rfl⟩)
    have hY : Continuous (fun t => Y.y₁ t L) := Y.contX.comp (continuous_id.prodMk continuous_const)
    exact ((hY.continuousOn.mul hbd).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h0 : (∫ x, y₀ x * φ (0,x) ∂intervalMeasure L) =
      ∫ x, Y.y 0 x * φ (0,x) ∂intervalMeasure L := by
    apply integral_congr_ae
    filter_upwards [initial] with x hx
    rw [hx]
  have hc : (∫ t, u t * dxField L 1 φ t L ∂intervalMeasure T) = ∫ t, D t ∂intervalMeasure T := by
    apply integral_congr_ae
    filter_upwards [control] with t ht
    rw [ht]
  have hsp : (∫ t, ∫ x, state t x * (dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x) -
      state t x * grad t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
      ∫ t, (F t-D t) ∂intervalMeasure T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hti
    have ht := Ioo_subset_Icc_self hti
    refine Eq.trans (integral_congr_ae ?_) (classical_spatial_green hL hT Y hφ ht (right t ht))
    filter_upwards [fieldState_ae hL.le _ Y.contY t,fieldState_ae hL.le _ Y.contX t] with x hy hg
    change state t x = _ at hy
    change grad t x = _ at hg
    rw [hy,hg]
  change _ + _ + (∫ t, ∫ x, state t x * _ - state t x * grad t x * _ ∂intervalMeasure L
    ∂intervalMeasure T) = 0
  rw [h0,hc,hsp,integral_sub hF hD]
  have htime := classical_temporal_green hL hT Y hφ
  change (∫ t, F t ∂intervalMeasure T) = _ at htime
  rw [htime]
  ring

end KdV
