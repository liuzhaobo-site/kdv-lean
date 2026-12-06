module

public import KdV.Control.ZeroExtension
public import KdV.Control.WeakEnergyUnique
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory

/-- Delay by h, with a zero past and no periodic identification. -/
def rightShift {E : Type*} [Zero E] (h : ℝ) (f : ℝ → E) : ℝ → E :=
  (Ioi h).indicator (fun t => f (t-h))

theorem rightShift_measure {S h : ℝ} (hh : 0 ≤ h) :
    MeasurePreserving (fun t : ℝ => t-h) ((intervalMeasure S).restrict (Ioi h)) (intervalMeasure (S-h)) := by
  have he : (Ioi h ∩ Ioo 0 S) = (fun t : ℝ => t-h) ⁻¹' Ioo 0 (S-h) := by
    ext t; simp only [mem_inter_iff,mem_Ioi,mem_Ioo,mem_preimage]; constructor <;> intro ht <;> constructor <;> grind
  rw [intervalMeasure,Measure.restrict_restrict measurableSet_Ioi,he]
  exact (measurePreserving_sub_right volume h).restrict_preimage_emb (measurableEmbedding_subRight h) _

theorem rightShift_ae_transfer {S h : ℝ} (hh : 0 ≤ h) {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂intervalMeasure S, P t) : ∀ᵐ t ∂intervalMeasure S, h<t → P (t-h) := by
  apply (ae_restrict_iff' measurableSet_Ioi).mp
  exact (rightShift_measure (S := S) hh).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (sub_le_self S hh)) hp)

theorem rightShift_memLp {E : Type*} [NormedAddCommGroup E] {S h : ℝ} (hh : 0 ≤ h)
    {p : ENNReal} {f : ℝ → E} (hf : MemLp f p (intervalMeasure S)) :
    MemLp (rightShift h f) p (intervalMeasure S) := by
  apply (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
  exact (hf.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (sub_le_self S hh)))).comp_measurePreserving
    (rightShift_measure hh)

def rightShiftLp {E : Type*} [NormedAddCommGroup E] {S h : ℝ} (hh : 0 ≤ h)
    {p : ENNReal} (f : Lp E p (intervalMeasure S)) : Lp E p (intervalMeasure S) :=
  (rightShift_memLp hh (Lp.memLp f)).toLp

theorem rightShiftLp_ae {E : Type*} [NormedAddCommGroup E] {S h : ℝ} (hh : 0 ≤ h)
    {p : ENNReal} (f : Lp E p (intervalMeasure S)) :
    ⇑(rightShiftLp hh f) =ᵐ[intervalMeasure S] rightShift h f := (rightShift_memLp hh (Lp.memLp f)).coeFn_toLp

theorem rightShiftLp_norm_le {E : Type*} [NormedAddCommGroup E] {S h : ℝ} (hh : 0 ≤ h)
    {p : ENNReal} [Fact (1 ≤ p)] (f : Lp E p (intervalMeasure S)) : ‖rightShiftLp hh f‖ ≤ ‖f‖ := by
  rw [rightShiftLp,Lp.norm_toLp,Lp.norm_def,rightShift,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet]
  have hμ : intervalMeasure (S-h) ≤ intervalMeasure S := Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (sub_le_self S hh))
  have he := eLpNorm_comp_measurePreserving (p := p) ((Lp.aestronglyMeasurable f).mono_measure hμ) (rightShift_measure hh)
  change (eLpNorm (⇑f ∘ (·-h)) p _).toReal ≤ _
  rw [he]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hμ)

theorem rightShiftLp_sub {E : Type*} [NormedAddCommGroup E] {S h : ℝ} (hh : 0 ≤ h)
    {p : ENNReal} (f g : Lp E p (intervalMeasure S)) :
    rightShiftLp hh (f-g) = rightShiftLp hh f-rightShiftLp hh g := by
  apply Lp.ext
  filter_upwards [rightShiftLp_ae hh (f-g),Lp.coeFn_sub (rightShiftLp hh f) (rightShiftLp hh g),
    rightShiftLp_ae hh f,rightShiftLp_ae hh g,rightShift_ae_transfer hh (Lp.coeFn_sub f g)] with t h₁ h₂ hf hg h₃
  rw [h₁,h₂,Pi.sub_apply,hf,hg]
  by_cases ht : h<t
  · simpa [rightShift,ht] using h₃ ht
  · simp [rightShift,ht]

theorem rightShift_continuousOn {E : Type*} [NormedAddCommGroup E] {S h : ℝ}
    (hS : 0 ≤ S) (hh : 0 ≤ h) {y : ℝ → E} (hy : ContinuousOn y (Icc 0 S)) (h0 : y 0=0) :
    ContinuousOn (rightShift h y) (Icc 0 S) := by
  have he : rightShift h y = fun t => y (max 0 (t-h)) := by
    funext t; by_cases ht : h<t
    · simp [rightShift,ht,max_eq_right (sub_nonneg.mpr ht.le)]
    · simp [rightShift,ht,max_eq_left (sub_nonpos.mpr (le_of_not_gt ht)),h0]
  rw [he]
  apply hy.comp (show ContinuousOn (fun t : ℝ => max 0 (t-h)) _ by fun_prop)
  exact fun t ht => ⟨le_max_left ..,max_le hS ((sub_le_self t hh).trans ht.2)⟩

/-- Change of variables in the delayed trajectory, also valid for a delay
longer than the observation interval. -/
theorem rightShift_integral {E F : Type*} [Zero E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S h : ℝ} (hh : 0 ≤ h) (f : ℝ → E) (B : ℝ → E → F) (hB : ∀ t, B t 0 = 0) :
    (∫ t, B t (rightShift h f t) ∂intervalMeasure S) =
      ∫ s, B (s+h) (f s) ∂intervalMeasure (S-h) := by
  have he (t : ℝ) : B t (rightShift h f t) =
      (Ioi h).indicator (fun t => B ((t-h)+h) (f (t-h))) t := by
    by_cases ht : h<t <;> simp [rightShift,ht,hB]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  exact (rightShift_measure (S := S) hh).integral_comp (measurableEmbedding_subRight h) (fun t => B (t+h) (f t))

theorem integral_prefix_of_tail_zero {S r : ℝ} (hr : r ≤ S) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) (hg : ∀ t ∈ Ioo 0 S, r ≤ t → g t = 0) :
    (∫ t,g t ∂intervalMeasure r) = ∫ t,g t ∂intervalMeasure S := by
  rw [← nested_interval_measure hr,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  by_cases hi : t<r
  · exact indicator_of_mem (show t ∈ Ioo 0 r from ⟨ht.1,hi⟩) _
  · rw [indicator_of_notMem (fun ht' => hi ht'.2),hg t ht (le_of_not_gt hi)]

end KdV
