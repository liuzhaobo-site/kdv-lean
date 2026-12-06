module
public import KdV.Paper.FixedRadius
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourierTransform ComplexConjugate
open scoped SchwartzMap
namespace KdV

def conjugateL2 : WholeL2 →L[ℝ] WholeL2 := Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

def reflectL2 : WholeL2 →ₗᵢ[ℝ] WholeL2 := Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ => -t) (Measure.measurePreserving_neg volume)

theorem conjugateL2_ae (f : WholeL2) : ⇑(conjugateL2 f) =ᵐ[volume] fun t => conj (f t) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

theorem reflectL2_ae (f : WholeL2) : ⇑(reflectL2 f) =ᵐ[volume] fun t => f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem conjugateL2_norm (f : WholeL2) : ‖conjugateL2 f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ((conjugateL2_ae f).mono (fun t h => by rw [h]; simp))

private theorem integralFourier_conjugate (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t => conj (f t)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [smul_eq_mul,← Complex.exp_conj]
  ring_nf
  exact Or.inl (by rw [map_ofNat])

/-- The Plancherel transform of complex conjugation is conjugation and
frequency reflection. The identity extends from Schwartz functions by density. -/
theorem fourier_conjugateL2 (f : WholeL2) : 𝓕 (conjugateL2 f) = conjugateL2 (reflectL2 (𝓕 f)) := by
  let P := fun u : WholeL2 => 𝓕 (conjugateL2 u) = conjugateL2 (reflectL2 (𝓕 u))
  apply (SchwartzMap.denseRange_toLpCLM (p := 2) (E := ℝ) (F := ℂ) ENNReal.ofNat_ne_top).induction_on (p := P) f
  · apply isClosed_eq
    · exact (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp conjugateL2.continuous
    · exact conjugateL2.continuous.comp (reflectL2.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  intro u
  let V := u.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have e : conjugateL2 (u.toLp 2) = V.toLp 2 := by
    apply Lp.ext
    filter_upwards [conjugateL2_ae (u.toLp 2),u.coeFn_toLp (p := 2),V.coeFn_toLp (p := 2)] with t hc hu hv
    rw [hc,hv,hu]; rfl
  change 𝓕 (conjugateL2 (u.toLp 2)) = conjugateL2 (reflectL2 (𝓕 (u.toLp 2)))
  rw [e,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have n : ∀ᵐ t ∂(volume : Measure ℝ), (𝓕 u).toLp 2 volume (-t) = (𝓕 u) (-t) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae ((𝓕 u).coeFn_toLp 2 volume)
  filter_upwards [(𝓕 V).coeFn_toLp (p := 2),conjugateL2_ae (reflectL2 ((𝓕 u).toLp 2)),reflectL2_ae ((𝓕 u).toLp 2),n] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact integralFourier_conjugate u t

private theorem conjugateReflect_ae (f : WholeL2) :
    ⇑(conjugateL2 (reflectL2 f)) =ᵐ[volume] fun t => conj (f (-t)) := by
  filter_upwards [conjugateL2_ae (reflectL2 f),reflectL2_ae f] with t hc hr
  rw [hc,hr]

/-- For an extension of a real control, taking its real part preserves the
interval restriction and contracts the weighted Fourier norm. -/
theorem exists_real_extension_le {T s a : ℝ} {u : IntervalL2 T} (h : a ∈ extensionNorms s u) :
    ∃ b ∈ realExtensionNorms s u, b ≤ a := by
  obtain ⟨U,W,hinit,hweighted,rfl⟩ := h
  let c := (1/2:ℂ)
  let V : WholeL2 := c • (U + conjugateL2 U)
  let X : WholeL2 := conjugateL2 (reflectL2 W)
  let Z : WholeL2 := c • (W+X)
  have hV : ⇑V =ᵐ[volume] fun t => ((U t).re : ℂ) := by
    filter_upwards [Lp.coeFn_smul c (U+conjugateL2 U),Lp.coeFn_add U (conjugateL2 U),conjugateL2_ae U] with t hv ha hc
    change V t = c • ((U+conjugateL2 U) t) at hv
    rw [hv,ha,Pi.add_apply,hc,smul_eq_mul]
    apply Complex.ext <;> simp [c,Complex.mul_re,Complex.mul_im]
    ring
  have hr : ∀ᵐ ξ ∂(volume : Measure ℝ), W (-ξ) = fourierWeight s (-ξ) • (𝓕 U) (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hweighted
  have F : 𝓕 V = c • (𝓕 U + conjugateL2 (reflectL2 (𝓕 U))) := by
    rw [show V = _ from rfl,FourierTransform.fourier_smul,FourierTransform.fourier_add,fourier_conjugateL2]
  refine ⟨‖Z‖,⟨V,Z,?_,?_,?_,rfl⟩,?_⟩
  · exact hV.mono (fun t ht => by rw [ht]; rfl)
  · filter_upwards [hV.filter_mono (ae_mono Measure.restrict_le_self),hinit] with t hv hi
    rw [hv,hi]; rfl
  · rw [F]
    let J := conjugateL2 (reflectL2 (𝓕 U))
    filter_upwards [Lp.coeFn_smul c (W+X),Lp.coeFn_add W X,conjugateReflect_ae W,hweighted,hr,
      Lp.coeFn_smul c (𝓕 U+J),Lp.coeFn_add (𝓕 U) J,conjugateReflect_ae (𝓕 U)] with t hz ha hx hw hw' hF hA hJ
    change Z t = c • (W+X) t at hz
    change X t = _ at hx
    change J t = _ at hJ
    change Z t = fourierWeight s t • (c • (𝓕 U + J) : WholeL2) t
    change (c • (𝓕 U + J) : WholeL2) t = c • (𝓕 U + J : WholeL2) t at hF
    rw [hz,hF,ha,hA,Pi.add_apply,Pi.add_apply,hx,hJ,hw,hw']
    simp only [fourierWeight,neg_sq,Complex.real_smul,smul_eq_mul,map_mul,Complex.conj_ofReal]
    ring
  · have hZ : ‖Z‖ ≤ ‖c‖*(‖W‖+‖X‖) := by
      rw [show Z = c • (W+X) from rfl,norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)
    have hX : ‖X‖ = ‖W‖ := (conjugateL2_norm _).trans (reflectL2.norm_map W)
    rw [hX] at hZ
    calc
      ‖Z‖ ≤ ‖c‖*(‖W‖+‖W‖) := hZ
      _ = ‖W‖ := by simp [c]; ring

theorem extensionNorms_real_nonempty_iff {T s : ℝ} (u : IntervalL2 T) :
    (realExtensionNorms s u).Nonempty ↔ (extensionNorms s u).Nonempty := by
  constructor
  · exact fun h => h.mono (realExtensionNorms_subset u)
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := exists_real_extension_le ha
    exact ⟨b,hb⟩

/-- Complex whole-line extensions induce exactly the restriction norm from
real whole-line H^s on real controls. -/
theorem restrictionNorm_eq_real {T s : ℝ} (hs : 0 ≤ s) (u : IntervalL2 T)
    (ext : (extensionNorms s u).Nonempty) :
    restrictionNorm s u = sInf (realExtensionNorms s u) := by
  apply le_antisymm (restrictionNorm_le_real hs u ((extensionNorms_real_nonempty_iff u).2 ext))
  apply le_csInf ext
  intro a ha
  obtain ⟨b,hb,hle⟩ := exists_real_extension_le ha
  exact (csInf_le ⟨‖u‖,fun _ h => norm_le_extension hs (realExtensionNorms_subset u h)⟩ hb).trans hle

end KdV
