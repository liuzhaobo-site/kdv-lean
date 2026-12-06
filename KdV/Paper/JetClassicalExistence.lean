module
public import KdV.Control.TranslationJet
public import KdV.Control.EllipticRegularity
public import KdV.Control.WeakElliptic
public import KdV.Paper.CylinderExistence

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter
open scoped Topology

theorem smoothInput_dirichletSlice {L : ℝ} (hL : 0 < L) (ψ : SmoothInput L) :
    DirichletSlice L (testState ψ) (testState (testDerivative ψ)) := by
  obtain ⟨h₀,h₁,_⟩ := test_iterate_boundary ψ 0
  change ψ 0 = 0 at h₀
  change ψ L = 0 at h₁
  have F (x : ℝ) (hx : x ∈ Icc 0 L) : (∫ s in 0..x, testState (testDerivative ψ) s) = ψ x := by
    rw [interval_integral_congr_from_ae hx (smooth_memLp (testDerivative ψ)).coeFn_toLp]
    have hg : IntervalIntegrable (⇑(testDerivative ψ)) volume 0 x :=
      (testDerivative ψ).contDiff.continuous.intervalIntegrable 0 x
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ t)
      (fun t _ => (ψ.contDiff.differentiable (by simp) t).hasDerivAt) hg
    exact H.trans (by rw [h₀,sub_zero])
  refine ⟨?_,(F L (right_mem_Icc.mpr hL.le)).trans h₁⟩
  filter_upwards [(smooth_memLp ψ).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  exact hx.trans (F x (Ioo_subset_Icc_self hi)).symm

theorem classical_of_secondEnergyJet {L T : ℝ} (hc : Critical L) (hL : 0 < L) (hT : 0 < T)
    (U : SecondEnergyJet hL.le hT.le) (ψ : SmoothInput L) (g : SmoothInput T)
    (hi : energyCurve U.y 0 = testState ψ)
    (hw : WeakIdentity L T (testState ψ) (testState g) (energyCurve U.y) U.y.val.2) :
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x := by
  obtain ⟨R⟩ := shifts_exist hc
  have hg := U.controlledGraph_of_weak hc hL hT g.contDiff.continuous.continuousOn (smooth_memLp g).coeFn_toLp hw
  obtain ⟨Y,he,_,hb⟩ := U.classicalSource_exists hL hT R g g.contDiff.continuous.continuousOn hg
  refine ⟨Y,hb,?_⟩
  have h₀ := he 0 (left_mem_Icc.mpr hT.le)
  rw [hi] at h₀
  exact fun _ hx => interval_trace_unique hL (h₀.symm.trans (smooth_memLp ψ).coeFn_toLp)
    (Y.contY.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨left_mem_Icc.mpr hT.le,ht⟩))
    ψ.contDiff.continuous.continuousOn hx

/-- Final classical-data assembly for a smooth translated mother solution.
The first compatibility jet may be evaluated from any left prehistory with the
indicated derivative. Initial H¹₀ traces follow from compact support. -/
theorem classical_of_translated_family {L T S a : ℝ} (hc : Critical L) (hL : 0 < L)
    (hT : 0 < T) (hS : 0 ≤ S) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (ψ η : SmoothInput L) (g : SmoothInput T) (F : ℝ → EnergyBanach hL.le hS)
    (hf : ContDiffAt ℝ 2 F 0)
    (he : ∀ t ∈ Icc 0 T, (fun h => energyCurve (F h) (a+t)) =ᶠ[𝓝 0]
      (fun h => energyCurve (F 0) (a+t+h)))
    (P : ℝ → IntervalL2 L) (hp : P a = testState ψ)
    (hP : HasDerivWithinAt P (testState η) (Iic a) a)
    (hist : energyCurve (F 0) =ᶠ[𝓝[Iic a] a] P)
    (hw : let y := translatedEnergy hT.le ha haT (F 0)
          WeakIdentity L T (testState ψ) (testState g) (energyCurve y) y.val.2) :
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x := by
  have e := he 0 (left_mem_Icc.mpr hT.le)
  simp only [add_zero] at e
  obtain ⟨hy,hv⟩ := translated_initial_velocity F hf a e P (testState η) hP hist
  have hy' := hy.trans hp
  let U := translatedSecondJet hT.le ha haT F hf he (testState (testDerivative ψ)) (testState (testDerivative η))
    (hy' ▸ smoothInput_dirichletSlice hL ψ) (hv ▸ smoothInput_dirichletSlice hL η)
  apply classical_of_secondEnergyJet hc hL hT U ψ g _ hw
  exact (translatedEnergy_initial hT.le ha haT (F 0)).trans hy'

end KdV
