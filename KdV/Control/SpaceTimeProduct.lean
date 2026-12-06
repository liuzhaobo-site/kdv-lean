module

public import KdV.Control.EnergySpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

open MeasureTheory Set
namespace KdV

theorem memLp_primitive_product {L : ℝ} (hL : 0 ≤ L) (g v : IntervalL2 L) :
    MemLp (fun x => primitiveCLM hL g x*v x) 2 (intervalMeasure L) ∧
      ∀ᵐ x ∂intervalMeasure L,
        ‖primitiveCLM hL g x*v x‖ ≤ ‖((Real.sqrt L*‖g‖) • v : IntervalL2 L) x‖ := by
  let C := Real.sqrt L*‖g‖
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hbound : ∀ᵐ x ∂intervalMeasure L, ‖primitiveCLM hL g x*v x‖ ≤ ‖(C • v : IntervalL2 L) x‖ := by
    filter_upwards [primitiveCLM_ae hL g,Lp.coeFn_smul C v,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hg hv hx
    rw [hg,hv]
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (primitive_l2_bound ⟨hx.1.le,hx.2.le⟩ g) (abs_nonneg _)
  exact ⟨(Lp.memLp (C • v)).mono ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable v)) hbound,hbound⟩

def primitiveProduct {L : ℝ} (hL : 0 ≤ L) (g v : IntervalL2 L) : IntervalL2 L :=
  (memLp_primitive_product hL g v).1.toLp

theorem primitiveProduct_ae {L : ℝ} (hL : 0 ≤ L) (g v : IntervalL2 L) :
    ⇑(primitiveProduct hL g v) =ᵐ[intervalMeasure L] fun x => primitiveCLM hL g x*v x :=
  (memLp_primitive_product hL g v).1.coeFn_toLp

theorem primitiveProduct_bound {L : ℝ} (hL : 0 ≤ L) (g v : IntervalL2 L) :
    ‖primitiveProduct hL g v‖ ≤ Real.sqrt L*‖g‖*‖v‖ := by
  calc
    _ ≤ ‖(Real.sqrt L*‖g‖) • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [primitiveProduct_ae hL g v,(memLp_primitive_product hL g v).2] with x hx hb
      simpa only [hx] using hb
    _ = _ := by rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]

def primitiveProductLinear {L : ℝ} (hL : 0 ≤ L) :
    IntervalL2 L →ₗ[ℝ] IntervalL2 L →ₗ[ℝ] IntervalL2 L := by
  apply LinearMap.mk₂ ℝ (primitiveProduct hL)
  · intro g f v
    apply Lp.ext
    filter_upwards [primitiveProduct_ae hL (g+f) v,primitiveProduct_ae hL g v,primitiveProduct_ae hL f v,
      Lp.coeFn_add (primitiveCLM hL g) (primitiveCLM hL f),
      Lp.coeFn_add (primitiveProduct hL g v) (primitiveProduct hL f v)] with x ha hb hc hd he
    simp only [ha,map_add,he,Pi.add_apply,hb,hc,hd,add_mul]
  · intro a g v
    apply Lp.ext
    filter_upwards [primitiveProduct_ae hL (a • g) v,primitiveProduct_ae hL g v,
      Lp.coeFn_smul a (primitiveCLM hL g),Lp.coeFn_smul a (primitiveProduct hL g v)]
      with x ha hb hc hd
    simp only [ha,map_smul,hd,Pi.smul_apply,hb,hc,smul_eq_mul,mul_assoc]
  · intro g v w
    apply Lp.ext
    filter_upwards [primitiveProduct_ae hL g (v+w),primitiveProduct_ae hL g v,primitiveProduct_ae hL g w,
      Lp.coeFn_add v w,Lp.coeFn_add (primitiveProduct hL g v) (primitiveProduct hL g w)] with x ha hb hc hd he
    simp only [ha,he,Pi.add_apply,hb,hc,hd,mul_add]
  · intro a g v
    apply Lp.ext
    filter_upwards [primitiveProduct_ae hL g (a • v),primitiveProduct_ae hL g v,
      Lp.coeFn_smul a v,Lp.coeFn_smul a (primitiveProduct hL g v)] with x ha hb hc hd
    simp only [ha,hd,Pi.smul_apply,hb,hc,smul_eq_mul,mul_left_comm]

/-- Multiply the primitive of the first gradient by the second gradient. -/
def spatialProductCLM {L : ℝ} (hL : 0 ≤ L) :
    IntervalL2 L →L[ℝ] IntervalL2 L →L[ℝ] IntervalL2 L :=
  (primitiveProductLinear hL).mkContinuous₂ (Real.sqrt L) (primitiveProduct_bound hL)

theorem spatialProductCLM_norm {L : ℝ} (hL : 0 ≤ L) :
    ‖spatialProductCLM hL‖ ≤ Real.sqrt L :=
  LinearMap.mkContinuous₂_norm_le _ (Real.sqrt_nonneg _) _

/-- Continuous bilinear time Hölder operator L²ₜL²ₓ × L²ₜL²ₓ → L¹ₜL²ₓ. -/
def spaceTimeProductCLM {L : ℝ} (hL : 0 ≤ L) (T : ℝ) :=
  (spatialProductCLM hL).holderL (intervalMeasure T) 2 2 1

theorem spaceTimeProductCLM_norm {L : ℝ} (hL : 0 ≤ L) (T : ℝ) :
    ‖spaceTimeProductCLM hL T‖ ≤ Real.sqrt L :=
  ((spatialProductCLM hL).norm_holderL_le (μ := intervalMeasure T) (p := 2) (q := 2) (r := 1)).trans
    (spatialProductCLM_norm hL)

/-- For actual Dirichlet slices this Bochner L¹ function represents f gₓ.
The output norm is the time integral of its spatial Hilbert norm. No
separate measurable-selection or product-measurability premise is needed. -/
theorem spaceTime_product {L T : ℝ} (hL : 0 ≤ L) {f fₓ gₓ : ℝ → IntervalL2 L}
    (hfₓ : MemLp fₓ 2 (intervalMeasure T)) (hgₓ : MemLp gₓ 2 (intervalMeasure T))
    (htrace : ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (f t) (fₓ t)) :
    ∃ F : ℝ → IntervalL2 L, Integrable F (intervalMeasure T) ∧
      (∀ᵐ t ∂intervalMeasure T, ⇑(F t) =ᵐ[intervalMeasure L] fun x => f t x*gₓ t x) ∧
      (∫ t, ‖F t‖ ∂intervalMeasure T) ≤ Real.sqrt L*‖hfₓ.toLp‖*‖hgₓ.toLp‖ := by
  let B := spatialProductCLM hL
  let U := hfₓ.toLp
  let V := hgₓ.toLp
  let P := spaceTimeProductCLM hL T U V
  refine ⟨P, (memLp_one_iff_integrable.mp (Lp.memLp P)),?_,?_⟩
  · filter_upwards [B.coeFn_holder (r := 1) U V,hfₓ.coeFn_toLp,hgₓ.coeFn_toLp,htrace] with t hp hu hv ht
    change P t = B (U t) (V t) at hp
    change U t = fₓ t at hu
    change V t = gₓ t at hv
    rw [hp,hu,hv]
    have hy := ((dirichletSlice_iff hL _ _).mp ht).1
    rw [hy]
    exact primitiveProduct_ae hL (fₓ t) (gₓ t)
  · rw [← L1.norm_eq_integral_norm]
    calc
      ‖P‖ ≤ ‖spaceTimeProductCLM hL T‖*‖U‖*‖V‖ := (spaceTimeProductCLM hL T).le_opNorm₂ U V
      _ ≤ _ := by gcongr; exact spaceTimeProductCLM_norm hL T

/-- The continuous gradient projection of the energy Banach space. -/
def energyGradient {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    EnergyBanach hL hT →L[ℝ] MixedL2 T L :=
  (ContinuousLinearMap.snd ℝ _ _).comp (energyConstraints hL hT).ker.subtypeL

def energyProductCLM {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    EnergyBanach hL hT →L[ℝ] EnergyBanach hL hT →L[ℝ] Lp (IntervalL2 L) 1 (intervalMeasure T) :=
  (spaceTimeProductCLM hL T).bilinearComp (energyGradient hL hT) (energyGradient hL hT)

theorem energyProductCLM_bound {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (f g : EnergyBanach hL hT) :
    ‖energyProductCLM hL hT f g‖ ≤ Real.sqrt L * ‖f‖ * ‖g‖ := by
  have hgrad (u : EnergyBanach hL hT) : ‖energyGradient hL hT u‖ ≤ ‖u‖ := le_max_right ..
  calc
    _ ≤ ‖spaceTimeProductCLM hL T‖*‖energyGradient hL hT f‖*‖energyGradient hL hT g‖ :=
      (spaceTimeProductCLM hL T).le_opNorm₂ _ _
    _ ≤ _ := by gcongr; exacts [spaceTimeProductCLM_norm hL T,hgrad f,hgrad g]

theorem energyProductCLM_norm {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ‖energyProductCLM hL hT‖ ≤ Real.sqrt L :=
  (energyProductCLM hL hT).opNorm_le_bound₂ (Real.sqrt_nonneg _) (energyProductCLM_bound hL hT)

/-- The represented product is the value of the first energy state times the
spatial weak derivative of the second, almost everywhere on the physical rectangle. -/
theorem energyProductCLM_ae {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (f g : EnergyBanach hL hT) :
    ∀ᵐ t ∂intervalMeasure T, ⇑(energyProductCLM hL hT f g t) =ᵐ[intervalMeasure L]
      fun x => flattenProfile hT f.val.1 t x * g.val.2 t x := by
  filter_upwards [(spatialProductCLM hL).coeFn_holder (r := 1) f.val.2 g.val.2,
    (energyPair_iff hL hT f.val).mp f.property] with t ht hs
  have he : energyProductCLM hL hT f g t = primitiveProduct hL (f.val.2 t) (g.val.2 t) := ht
  rw [he, ((dirichletSlice_iff hL _ _).mp hs).1]
  exact primitiveProduct_ae hL (f.val.2 t) (g.val.2 t)

end KdV
