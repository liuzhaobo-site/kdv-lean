module
public import KdV.Control.Primitive
public import KdV.Lift.ClassicalLift

@[expose] public section
namespace KdV
open MeasureTheory Set

noncomputable def fieldProfile (L : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (t : ℝ) : OnSegment L ℝ := ⟨fun x => f t x, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

noncomputable def fieldState {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (t : ℝ) : IntervalL2 L :=
  profileToLp hL (fieldProfile L f hf t)

theorem fieldState_continuous {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) : Continuous (fieldState hL f hf) := by
  apply (profileToLp hL).continuous.comp
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

theorem fieldState_ae {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (t : ℝ) :
    ⇑(fieldState hL f hf t) =ᵐ[intervalMeasure L] f t := by
  filter_upwards [profileToLp_ae hL (fieldProfile L f hf t),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  exact hx.trans (by
    unfold flattenProfile
    rw [projIcc_of_mem hL (Ioo_subset_Icc_self hi)]
    rfl)

theorem continuous_memLp_segment {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (intervalMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) T) hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

theorem classical_dirichlet_slice {L T : ℝ} (hL : 0 < L) (Y : Lift.ClassicalSource L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (right : Y.y t L = 0) :
    DirichletSlice L (fieldState hL.le Y.y Y.contY t) (fieldState hL.le Y.y₁ Y.contX t) := by
  let g := fieldState hL.le Y.y₁ Y.contX t
  have hg := fieldState_ae hL.le _ Y.contX t
  have hcx : Continuous (Y.y₁ t) := Y.contX.comp (continuous_const.prodMk continuous_id)
  have eqInt (x) (hx : x ∈ Icc 0 L) : (∫ s in (0:ℝ)..x, g s) = Y.y t x := by
    have hi : ⇑g =ᵐ[volume.restrict (Ioo 0 x)] Y.y₁ t :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl) hg
    calc
      (∫ s in (0:ℝ)..x, g s) = ∫ s in (0:ℝ)..x, Y.y₁ t s := by
        rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1,
          integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae hi
      _ = Y.y t x - Y.y t 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (Y.space t s (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ hs))).1)
        (hcx.intervalIntegrable 0 x)
      _ = _ := by rw [Y.left t ht,sub_zero]
  constructor
  · filter_upwards [fieldState_ae hL.le _ Y.contY t,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x ex hi
    exact ex.trans (eqInt x (Ioo_subset_Icc_self hi)).symm
  · exact (eqInt L ⟨hL.le,le_rfl⟩).trans right

end KdV
