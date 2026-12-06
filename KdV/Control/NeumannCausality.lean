module

public import KdV.Control.NonlinearNeumann
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 700000

open MeasureTheory Set
open scoped InnerProductSpace
namespace KdV

/-- Zero the time profile after t. Time itself carries the restricted measure on (0,T). -/
def beforeTime {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (f : Lp E p (intervalMeasure T)) : Lp E p (intervalMeasure T) :=
  ((Lp.memLp f).indicator (s := Ioo (0:ℝ) t) measurableSet_Ioo.nullMeasurableSet).toLp (f := (Ioo 0 t).indicator (⇑f))

theorem beforeTime_ae {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (f : Lp E p (intervalMeasure T)) :
    ⇑(beforeTime t f) =ᵐ[intervalMeasure T] (Ioo 0 t).indicator (⇑f) :=
  ((Lp.memLp f).indicator (s := Ioo (0:ℝ) t) measurableSet_Ioo.nullMeasurableSet).coeFn_toLp

theorem beforeTime_norm {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)]
    (t : ℝ) (f : Lp E p (intervalMeasure T)) : ‖beforeTime t f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [beforeTime_ae t f] with x hx
  rw [hx]; exact norm_indicator_le_norm_self _ _

theorem beforeTime_add {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)]
    (t : ℝ) (f g : Lp E p (intervalMeasure T)) :
    beforeTime t (f+g) = beforeTime t f + beforeTime t g := by
  apply Lp.ext
  filter_upwards [beforeTime_ae t (f+g),beforeTime_ae t f,beforeTime_ae t g,
    Lp.coeFn_add f g,Lp.coeFn_add (beforeTime t f) (beforeTime t g)] with s ha hb hc hd he
  change beforeTime t (f+g) s = (beforeTime t f + beforeTime t g) s
  rw [ha, he,Pi.add_apply,hb,hc]
  by_cases hs : s ∈ Ioo 0 t
  · simpa only [indicator_of_mem hs,Pi.add_apply] using hd
  · simp only [indicator_of_notMem hs,add_zero]

theorem beforeTime_neg {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)]
    (t : ℝ) (f : Lp E p (intervalMeasure T)) : beforeTime t (-f) = -(beforeTime t f) := by
  apply Lp.ext
  filter_upwards [beforeTime_ae t (-f),beforeTime_ae t f,Lp.coeFn_neg f,Lp.coeFn_neg (beforeTime t f)]
    with s ha hb hc hd
  change beforeTime t (-f) s = (-(beforeTime t f)) s
  rw [ha,hd,Pi.neg_apply,hb]
  by_cases hs : s ∈ Ioo 0 t
  · simpa only [indicator_of_mem hs,Pi.neg_apply] using hc
  · simp only [indicator_of_notMem hs,neg_zero]

theorem beforeTime_terminal {T : ℝ} {p : ENNReal} {E : Type*} [NormedAddCommGroup E]
    (f : Lp E p (intervalMeasure T)) : beforeTime T f = f := by
  apply Lp.ext
  filter_upwards [beforeTime_ae T f,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hs
  rw [ht,indicator_of_mem hs]

theorem beforeTime_square {L T t : ℝ} (ht : t ∈ Icc 0 T) (U : MixedL2 T L) :
    ‖beforeTime t U‖^2 = ∫ s in 0..t, ‖U s‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫ s, (Ioo 0 t).indicator (fun s => ‖U s‖^2) s ∂intervalMeasure T := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [beforeTime_ae t U] with s hs
      by_cases hi : s ∈ Ioo 0 t <;> simp [hs,hi]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo]
      have hμ : (intervalMeasure T).restrict (Ioo 0 t) = volume.restrict (Ioo 0 t) := by
        rw [intervalMeasure,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr
          (Ioo_subset_Ioo le_rfl ht.2)]
      rw [hμ]

theorem beforeTime_norm_cont {L T : ℝ} (hT : 0 ≤ T) (U : MixedL2 T L) :
    ContinuousOn (fun t => ‖beforeTime t U‖) (Icc 0 T) := by
  have hi : IntervalIntegrable (fun s => ‖U s‖^2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hc : ContinuousOn (fun t => ∫ s in 0..t, ‖U s‖^2) (Icc 0 T) :=
    uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  apply (Real.continuous_sqrt.comp_continuousOn hc).congr
  intro t ht
  change ‖beforeTime t U‖ = Real.sqrt (∫ s in 0..t, ‖U s‖^2)
  rw [← beforeTime_square ht U,Real.sqrt_sq (norm_nonneg _)]

theorem beforeTime_product {L T : ℝ} (hL : 0 ≤ L) (t : ℝ) (U V : MixedL2 T L) :
    beforeTime t (spaceTimeProductCLM hL T U V) =
      spaceTimeProductCLM hL T (beforeTime t U) (beforeTime t V) := by
  let B := spatialProductCLM hL
  let P := spaceTimeProductCLM hL T
  apply Lp.ext
  filter_upwards [beforeTime_ae t (P U V),B.coeFn_holder (r := 1) U V,
    B.coeFn_holder (r := 1) (beforeTime t U) (beforeTime t V),beforeTime_ae t U,beforeTime_ae t V]
    with s hp h₀ h₁ hu hv
  change P U V s = B (U s) (V s) at h₀
  change P (beforeTime t U) (beforeTime t V) s = B (beforeTime t U s) (beforeTime t V s) at h₁
  change beforeTime t (P U V) s = P (beforeTime t U) (beforeTime t V) s
  rw [hp,h₁,hu,hv]
  by_cases hs : s ∈ Ioo 0 t <;> simp [hs,h₀]

namespace LinearNeumannResponse

variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (F : LinearNeumannResponse hL hT)

/-- The linear source response up to t is unaffected by changing the source after t.
Only its gradient on (0,t) is needed for the argument. -/
def Causal : Prop := ∀ t ∈ Icc 0 T, ∀ q : KdVForcing L T,
  beforeTime t (energyGradient hL hT (F.source q)) =
    beforeTime t (energyGradient hL hT (F.source (beforeTime t q)))

theorem causal_prefix_bound (hcausal : F.Causal) {d : NeumannData L T} {Y : EnergyBanach hL hT}
    (hY : Y = F.data d + F.duhamel Y Y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖beforeTime t (energyGradient hL hT Y)‖ ≤ ‖F.data d‖ +
      (‖F.source‖*Real.sqrt L)*‖beforeTime t (energyGradient hL hT Y)‖^2 := by
  let G := energyGradient hL hT
  let U := G Y
  let P := spaceTimeProductCLM hL T
  have hG (a : EnergyBanach hL hT) : ‖G a‖ ≤ ‖a‖ := le_max_right ..
  have hrep := congrArg (fun a => beforeTime t (G a)) hY
  rw [map_add,beforeTime_add,F.duhamel_apply,hcausal t ht] at hrep
  change beforeTime t U = beforeTime t (G (F.data d)) +
    beforeTime t (G (F.source (beforeTime t (-(P U U))))) at hrep
  rw [beforeTime_neg,beforeTime_product] at hrep
  have hn := norm_add_le (beforeTime t (G (F.data d)))
    (beforeTime t (G (F.source (-(P (beforeTime t U) (beforeTime t U))))))
  rw [← hrep] at hn
  have h₁ := (beforeTime_norm t (G (F.data d))).trans (hG (F.data d))
  have h₂ (q : KdVForcing L T) : ‖beforeTime t (G (F.source (-q)))‖ ≤ ‖F.source‖*‖q‖ := by
    calc
      _ ≤ ‖G (F.source (-q))‖ := beforeTime_norm ..
      _ ≤ ‖F.source (-q)‖ := hG _
      _ ≤ _ := by simpa only [norm_neg] using F.source.le_opNorm (-q)
  have hp : ‖P (beforeTime t U) (beforeTime t U)‖ ≤
      Real.sqrt L*‖beforeTime t U‖*‖beforeTime t U‖ :=
    (P.le_opNorm₂ _ _).trans (by gcongr; exact spaceTimeProductCLM_norm hL T)
  change ‖beforeTime t U‖ ≤ _
  nlinarith only [hn,h₁,h₂ (P (beforeTime t U) (beforeTime t U)),
    mul_le_mul_of_nonneg_left hp (norm_nonneg F.source)]

/-- No smallness of the candidate Y is assumed. A continuous prefix norm
starting at zero cannot reach R, since its linear and source contributions
there would total at most 3R/4. -/
theorem all_mild_in_ball (hcausal : F.Causal) {d : NeumannData L T} {Y : EnergyBanach hL hT}
    (hY : Y = F.data d + F.duhamel Y Y) {R : ℝ} (hR : 0 < R)
    (hd : ‖F.data d‖ ≤ R/2) (hs : ‖F.source‖*Real.sqrt L*R ≤ 1/4) :
    ‖Y‖ ≤ R := by
  let U := energyGradient hL hT Y
  let g := fun t => ‖beforeTime t U‖
  have h0 : g 0 = 0 := by
    have h := beforeTime_square (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) U
    simp only [intervalIntegral.integral_same] at h
    exact (sq_eq_zero_iff.mp h)
  have hEnd : g T = ‖U‖ := by simp [g,beforeTime_terminal]
  have hU : ‖U‖ ≤ R := by
    by_contra! hbad
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT (beforeTime_norm_cont hT U)
      (show R ∈ Icc (g 0) (g T) by rw [h0,hEnd]; exact ⟨hR.le,hbad.le⟩)
    have hb := F.causal_prefix_bound hcausal hY ht
    change g t ≤ ‖F.data d‖+(‖F.source‖*Real.sqrt L)*(g t)^2 at hb
    change g t = R at he
    rw [he] at hb
    nlinarith only [hb,hd,hR,mul_le_mul_of_nonneg_right hs hR.le]
  let P := spaceTimeProductCLM hL T
  have hP : ‖P U U‖ ≤ Real.sqrt L*R*R := (P.le_opNorm₂ U U).trans
    (by gcongr; exact spaceTimeProductCLM_norm hL T)
  have hlin : ‖F.duhamel Y Y‖ ≤ ‖F.source‖*‖P U U‖ := by
    rw [F.duhamel_apply,map_neg,norm_neg]; exact F.source.le_opNorm _
  have htot := norm_add_le (F.data d) (F.duhamel Y Y)
  rw [← hY] at htot
  nlinarith only [htot,hlin,hd,mul_le_mul_of_nonneg_right hs hR.le,
    mul_le_mul_of_nonneg_left hP (norm_nonneg F.source),hR]

/-- Pack an arbitrary weak energy solution as a mild fixed point, preserving
its continuous state at every physical time, including the endpoints. -/
theorem pack_energy_solution {d : NeumannData L T} {y : ℝ → IntervalL2 L}
    (hy : EnergySolution L T d.1 d.2 y) :
    ∃ Y : EnergyBanach hL hT, EqOn (flattenProfile hT Y.val.1) y (Icc 0 T) ∧
      Y = F.data d + F.duhamel Y Y := by
  obtain ⟨hcont,hin,_,g,hg,hdir,hweak⟩ := hy
  let u : OnSegment T (IntervalL2 L) := ⟨fun t => y t,continuousOn_iff_continuous_domRestrict.mp hcont⟩
  let v : MixedL2 T L := hg.toLp
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : flattenProfile hT u t = y t := by
    simp only [flattenProfile,projIcc_of_mem hT ht]; rfl
  have hv : ⇑v =ᵐ[intervalMeasure T] g := hg.coeFn_toLp
  have hk : (u,v) ∈ (energyConstraints hL hT).ker := by
    apply (energyPair_iff hL hT (u,v)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hdir,hv] with t ht hd he
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    simpa only [hu t ht',he] using hd
  let Y : EnergyBanach hL hT := ⟨(u,v),hk⟩
  refine ⟨Y, fun t ht => hu t ht, (F.mild_iff d Y).mpr ⟨(hu 0 ⟨le_rfl,hT⟩).trans hin,?_⟩⟩
  intro φ hφ
  have heq :
      (∫ t, ∫ x, flattenProfile hT u t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x) -
          flattenProfile hT u t x*v t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
      (∫ t, ∫ x, y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)-
          y t x*g t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hv] with t ht he
    rw [hu t ⟨ht.1.le,ht.2.le⟩,he]
  change _ + (∫ t, ∫ x, flattenProfile hT u t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x) -
          flattenProfile hT u t x*v t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) = 0
  rw [heq]; exact hweak φ hφ

/-- Uniqueness among all weak energy solutions for small data under the
linear causality hypothesis. No norm bound on either candidate appears. -/
theorem unique_energy_solution (hcausal : F.Causal) {d : NeumannData L T} (hd : ‖d‖ ≤ F.dataRadius)
    {y z : ℝ → IntervalL2 L} (hy : EnergySolution L T d.1 d.2 y)
    (hz : EnergySolution L T d.1 d.2 z) : EqOn y z (Icc 0 T) := by
  obtain ⟨Y,hyY,hY⟩ := F.pack_energy_solution hy
  obtain ⟨Z,hzZ,hZ⟩ := F.pack_energy_solution hz
  have hD : ‖F.data d‖ ≤ F.solutionRadius/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(‖F.data‖+1))).mp hd
    linarith [F.data.le_opNorm d,norm_nonneg d]
  have h1 := F.all_mild_in_ball hcausal hY F.solutionRadius_pos hD F.radius_contracts
  have h2 := F.all_mild_in_ball hcausal hZ F.solutionRadius_pos hD F.radius_contracts
  have he := F.small_unique F.radius_contracts hY hZ h1 h2
  exact hyY.symm.trans (he ▸ hzZ)

end LinearNeumannResponse
end KdV
