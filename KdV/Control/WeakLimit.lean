module
public import KdV.Control.NonlinearNeumann
public import KdV.Control.ClassicalProfiles
public import KdV.Control.AdjointDerivatives

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace KdV

/-- Continuous extension by projection to the closed space-time rectangle. -/
def clampField {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (k : SpaceTimeField) (t x : ℝ) :=
  k ((projIcc 0 T hT t : ℝ),(projIcc 0 L hL x : ℝ))

theorem clampField_cont {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) {k : SpaceTimeField}
    (hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L)) :
    Continuous (Function.uncurry (clampField hL hT k)) :=
  hk.comp_continuous (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
    (fun p => ⟨(projIcc 0 T hT p.1).property,(projIcc 0 L hL p.2).property⟩)

def rectState {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) {k : SpaceTimeField}
    (hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L)) :=
  fieldState hL _ (clampField_cont hL hT hk)

theorem rectState_cont {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) {k : SpaceTimeField}
    (hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L)) : Continuous (rectState hL hT hk) :=
  fieldState_continuous hL _ _

theorem rectState_ae {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) {k : SpaceTimeField}
    (hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(rectState hL hT hk t) =ᵐ[intervalMeasure L] fun x => k (t,x) := by
  filter_upwards [fieldState_ae hL _ (clampField_cont hL hT hk) t,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x he hx
  exact he.trans (by simp only [clampField,projIcc_of_mem hT ht,
    projIcc_of_mem hL (Ioo_subset_Icc_self hx)])

theorem segment_memLp {E : Type*} [NormedAddCommGroup E] {T : ℝ} (p : ENNReal)
    {f : ℝ → E} (hf : Continuous f) : MemLp f p (intervalMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) T) hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

theorem intervalInner_eq {L : ℝ} (w z : IntervalL2 L) {k : ℝ → ℝ}
    (hk : ⇑w =ᵐ[intervalMeasure L] k) :
    innerSL ℝ w z = ∫ x, z x * k x ∂intervalMeasure L := by
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  simp [hx]

theorem interval_mul_integrable {L : ℝ} (w z : IntervalL2 L) {k : ℝ → ℝ}
    (hk : ⇑w =ᵐ[intervalMeasure L] k) :
    Integrable (fun x => z x * k x) (intervalMeasure L) := by
  apply (L2.integrable_inner (𝕜 := ℝ) w z).congr
  filter_upwards [hk] with x hx
  simp [hx]

/-- Continuous functional on the time Lp space for a continuous rectangle test.
Its value is the Lebesgue iterated integral in the paper. -/
theorem rectPairing {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {k : SpaceTimeField} (hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L)) :
    ∃ F : Lp (IntervalL2 L) q (intervalMeasure T) →L[ℝ] ℝ, ∀ z,
      F z = (∫ t, ∫ x, z t x * k (t,x) ∂intervalMeasure L ∂intervalMeasure T) ∧
      Integrable (fun t => ∫ x, z t x * k (t,x) ∂intervalMeasure L) (intervalMeasure T) := by
  let μ := intervalMeasure T
  let B : IntervalL2 L →L[ℝ] IntervalL2 L →L[ℝ] ℝ := innerSL ℝ
  let hw := segment_memLp (T := T) p (rectState_cont hL hT hk)
  let w := hw.toLp
  refine ⟨B.lpPairing μ p q w, fun z => ?_⟩
  have he : (fun t => B (w t) (z t)) =ᵐ[μ]
      fun t => ∫ x, z t x*k (t,x) ∂intervalMeasure L := by
    filter_upwards [hw.coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
    change w t = rectState hL hT hk t at ht
    rw [ht]
    exact intervalInner_eq _ _ (rectState_ae hL hT hk (Ioo_subset_Icc_self hi))
  exact ⟨(B.lpPairing_eq_integral w z).trans (integral_congr_ae he),
    (memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp w) (Lp.memLp z))).congr he⟩



abbrev LinearInput (L T : ℝ) := NeumannData L T × KdVForcing L T

def testResidual {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (φ : SpaceTimeField)
    (z : LinearInput L T × EnergyBanach hL hT) :=
  (∫ x, z.1.1.1 x * φ (0,x) ∂intervalMeasure L) +
  (∫ t, z.1.1.2 t * dxField L 1 φ t L ∂intervalMeasure T) +
  (∫ t, ∫ x, flattenProfile hT z.2.val.1 t x *
    (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) +
    z.1.2 t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T)

set_option maxHeartbeats 1200000 in
/-- The entire weak residual is jointly continuous and real-linear in the data,
the interior source, and the energy solution. -/
theorem testResidual_eq_clm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {φ : SpaceTimeField}
    (hφ : AdjointTest L T φ)
    (h3 : ContinuousOn (fun p : ℝ × ℝ => dxField L 3 φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 L)) :
    ∃ U : (LinearInput L T × EnergyBanach hL.le hT.le) →L[ℝ] ℝ,
      ∀ z, U z = testResidual hL.le hT.le φ z := by
  let k : SpaceTimeField := fun p => dtField T φ p.1 p.2 + dxField L 1 φ p.1 p.2 + dxField L 3 φ p.1 p.2
  obtain ⟨ht,hx⟩ := adjoint_first_partials hL hT hφ
  have hk : ContinuousOn k (Icc 0 T ×ˢ Icc 0 L) := (ht.add hx).add h3
  obtain ⟨A,hA⟩ := rectPairing hL.le hT.le 2 2 hk
  obtain ⟨B,hB⟩ := rectPairing hL.le hT.le ⊤ 1 hφ.1.continuousOn
  let i := rectState hL.le hT.le hφ.1.continuousOn 0
  let b : OnSegment T ℝ := ⟨fun t => dxField L 1 φ t L,
    hx.comp_continuous (continuous_subtype_val.prodMk continuous_const)
       (fun t => ⟨t.property, hL.le, le_rfl⟩)⟩
  have hb : ⇑(profileToLp hT.le b) =ᵐ[intervalMeasure T] fun t => dxField L 1 φ t L := by
    filter_upwards [profileToLp_ae hT.le b, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht₁ hti
    exact ht₁.trans (by simp only [flattenProfile, projIcc_of_mem hT.le (Ioo_subset_Icc_self hti),b]; rfl)
  let P : EnergyBanach hL.le hT.le →L[ℝ] MixedL2 T L :=
    ((profileToLp hT.le).comp (ContinuousLinearMap.fst ℝ _ _)).comp (energyConstraints hL.le hT.le).ker.subtypeL
  let F := fun z : LinearInput L T × EnergyBanach hL.le hT.le =>
    innerSL ℝ i z.1.1.1 + innerSL ℝ (profileToLp hT.le b) z.1.1.2 + (A (P z.2) + B z.1.2)
  have hc : Continuous F :=
    ((((innerSL ℝ i).continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).add
      ((innerSL ℝ (profileToLp hT.le b)).continuous.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).add
      ((A.continuous.comp (P.continuous.comp continuous_snd)).add (B.continuous.comp (continuous_snd.comp continuous_fst))))
  let U : (LinearInput L T × EnergyBanach hL.le hT.le) →L[ℝ] ℝ :=
    { toFun := F
      map_add' := by intro z z'; simp [F,inner_add_right]; abel
      map_smul' := by intro c z; simp [F,real_inner_smul_right]; ring
      cont := hc }
  refine ⟨U,?_⟩
  intro z
  change _ + _ + (A (P z.2) + B z.1.2) = _
  rw [intervalInner_eq i _ (rectState_ae hL.le hT.le hφ.1.continuousOn ⟨le_rfl,hT.le⟩),
    intervalInner_eq _ _ hb,(hA _).1,(hB _).1,← integral_add (hA _).2 (hB _).2]
  unfold testResidual
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,profileToLp_ae hT.le z.2.val.1] with t hti hy
  have hy' : P z.2 t = flattenProfile hT.le z.2.val.1 t := hy
  rw [hy', ← integral_add
    (interval_mul_integrable _ _ (rectState_ae hL.le hT.le hk (Ioo_subset_Icc_self hti)))
    (interval_mul_integrable _ _ (rectState_ae hL.le hT.le hφ.1.continuousOn (Ioo_subset_Icc_self hti)))]

/-- Continuity in all three data and the solution of the paper's double-integral residual. -/
theorem testResidual_cont {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {φ : SpaceTimeField}
    (hφ : AdjointTest L T φ)
    (h3 : ContinuousOn (fun p : ℝ × ℝ => dxField L 3 φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 L)) :
    Continuous (testResidual hL.le hT.le φ) := by
  obtain ⟨U,hU⟩ := testResidual_eq_clm hL hT hφ h3
  exact U.continuous.congr hU

end KdV
