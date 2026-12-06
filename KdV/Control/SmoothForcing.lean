module

public import KdV.Control.HomogeneousGenerator
public import KdV.Moment.Balance
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace KdV

def ShiftFamily.orbitExtension {L T : ℝ} (R : ShiftFamily L) (hT : 0 ≤ T)
    (f : IntervalL2 L) (τ : ℝ) := R.homogeneous (projIcc 0 T hT τ) f

theorem ShiftFamily.orbitExtension_cont {L T : ℝ} (hc : Critical L) (R : ShiftFamily L)
    (hT : 0 ≤ T) (f : IntervalL2 L) : Continuous (R.orbitExtension hT f) :=
  (continuousOn_iff_continuous_domRestrict.mp (R.homogeneous_continuous hc hT f)).comp continuous_projIcc

theorem ShiftFamily.orbitExtension_eq {L T : ℝ} (R : ShiftFamily L) (hT : 0 ≤ T)
    (f : IntervalL2 L) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : R.orbitExtension hT f τ = R.homogeneous τ f := by
  simp [orbitExtension,projIcc_of_mem hT hτ]

/-- For temporal test functions supported in (0,T), this fixed-interval
convolution is the causal Duhamel integral with zero initial state. -/
def ShiftFamily.forcedOrbit {L T : ℝ} (R : ShiftFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) (t : ℝ) :=
  ∫ τ in (0:ℝ)..T, a (t-τ) • R.orbitExtension hT f τ

theorem ShiftFamily.forcedOrbit_deriv {L T : ℝ} (hc : Critical L) (R : ShiftFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) (t : ℝ) :
    HasDerivAt (R.forcedOrbit hT a f) (R.forcedOrbit hT (testDerivative a) f t) t := by
  let y := R.orbitExtension hT f
  let F := fun s τ => a (s-τ) • y τ
  let D := fun s τ => testDerivative a (s-τ) • y τ
  have hy : Continuous y := R.orbitExtension_cont hc hT f
  have hF (s : ℝ) : Continuous (F s) := (a.contDiff.continuous.comp (continuous_const.sub continuous_id)).smul hy
  have hD : Continuous (Function.uncurry D) :=
    ((testDerivative a).contDiff.continuous.comp (continuous_fst.sub continuous_snd)).smul (hy.comp continuous_snd)
  have ht : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ uIcc 0 T) hD.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) ht (.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable 0 T)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun τ hτ s hs => hC (s,τ) ⟨hs,uIoc_subset_uIcc hτ⟩) intervalIntegrable_const ?_).2
  apply Eventually.of_forall
  intro τ _ s _
  have da := ((a.contDiff.differentiable (by simp) (s-τ)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const τ)).smul_const (y τ)
  simpa [F,D,testDerivative] using da

theorem ShiftFamily.forcedOrbit_initial {L T : ℝ} (R : ShiftFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) : R.forcedOrbit hT a f 0 = 0 := by
  unfold forcedOrbit
  calc
    _ = ∫ _ in (0:ℝ)..T, (0 : IntervalL2 L) := intervalIntegral.integral_congr ?_
    _ = 0 := by simp
  intro τ hτ
  have hn : 0-τ ∉ tsupport a := fun hh =>
    (not_lt_of_ge (by linarith [(uIcc_of_le hT ▸ hτ).1] : 0-τ ≤ 0)) (a.tsupport_subset hh).1
  change a (0-τ) • R.orbitExtension hT f τ = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]

/-- The convolution satisfies the forced KdV evolution as an equality on
the differential graph, including the three homogeneous boundary conditions. -/
theorem ShiftFamily.forcedOrbit_graph {L T : ℝ} (hc : Critical L) (R : ShiftFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    OperatorGraph L (R.forcedOrbit hT a f t)
      (a t • f - R.forcedOrbit hT (testDerivative a) f t) := by
  let F := fun u => R.orbitExtension hT f u
  let G := fun u => R.orbitExtension hT (R.G f) u
  let w := fun u => a (t-u)
  let d := fun u => testDerivative a (t-u)
  have hF : Continuous F := R.orbitExtension_cont hc hT f
  have hG : Continuous G := R.orbitExtension_cont hc hT (R.G f)
  have hw : Continuous w := a.contDiff.continuous.comp (continuous_const.sub continuous_id)
  have hd : Continuous d := (testDerivative a).contDiff.continuous.comp (continuous_const.sub continuous_id)
  have hg (u : ℝ) (hu : u ∈ Icc 0 T) : G u = R.G (F u) := by
    dsimp [F,G,orbitExtension]; exact R.homogeneous_commute hc (projIcc 0 T hT u).property.1 _
  have dG (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt G (-(F u)) u := by
    have h := R.homogeneous_derivative hc hT (Ioo_subset_Icc_self hu) f
    rw [← R.orbitExtension_eq hT f (Ioo_subset_Icc_self hu)] at h
    exact (h.congr_of_mem (fun v hv => R.orbitExtension_eq hT _ hv) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  have dw (u : ℝ) : HasDerivAt w (-(d u)) u := by
    have h := (a.contDiff.differentiable (by simp) (t-u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub t)
    simpa [w,d,testDerivative,Function.comp_def,Function.comp_apply] using h
  have hD (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt (fun v => w v • G v)
      (-(w u • F u) - d u • G u) u := by
    convert (dw u).smul (dG u hu) using 1
    simp [sub_eq_add_neg]
  have hforce := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (hw.smul hG).continuousOn hD (((hw.smul hF).neg.sub (hd.smul hG)).intervalIntegrable 0 T)
  have hn : t-T ∉ tsupport a := fun hh => (not_lt_of_ge (sub_nonpos.mpr ht.2)) (a.tsupport_subset hh).1
  have he : w T = 0 := image_eq_zero_of_notMem_tsupport (f := (a : ℝ → ℝ)) hn
  have h₀ : G 0 = R.G f :=
    (R.orbitExtension_eq hT (R.G f) ⟨le_rfl,hT⟩).trans (R.homogeneous_zero hc _)
  have hwt : w 0 = a t := by simp [w]
  change _ = w T • G T - w 0 • G 0 at hforce
  rw [he,zero_smul,hwt,h₀,zero_sub,intervalIntegral.integral_sub (f := fun u => -(w u • F u)) (g := fun u => d u • G u)
      ((hw.smul hF).neg.intervalIntegrable _ _) ((hd.smul hG).intervalIntegrable _ _),
      intervalIntegral.integral_neg] at hforce
  have heq : (∫ u in (0:ℝ)..T, d u • G u) = R.G (R.forcedOrbit hT (testDerivative a) f t) := by
    calc
      _ = ∫ u in (0:ℝ)..T, R.G ((d • F) u) := intervalIntegral.integral_congr (by
        intro u hu
        change d u • G u = R.G (d u • F u)
        rw [map_smul,hg u (uIcc_of_le hT ▸ hu)])
      _ = _ := R.G.intervalIntegral_comp_comm ((hd.smul hF).intervalIntegrable 0 T)
  rw [heq] at hforce
  apply (R.graph _ _).mpr
  rw [map_sub,map_smul]
  change (∫ u in (0:ℝ)..T, w u • F u) = _
  linear_combination (norm := abel) -hforce

end KdV
