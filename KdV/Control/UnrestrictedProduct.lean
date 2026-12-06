module
public import KdV.Control.NonlinearNeumann
public import KdV.Control.SobolevRepresentative
@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set Filter MeasureTheory
namespace KdV

/-- The integration constant in the continuous representative of an H¹ slice.
It recovers the actual mean after adding the primitive of the derivative. -/
def weakSliceConstant {L : ℝ} (hL : 0 ≤ L) :
    (IntervalL2 L × IntervalL2 L) →L[ℝ] ℝ :=
  (1/L) • (rightTraceCLM hL).comp (ContinuousLinearMap.fst ℝ _ _ -
    (primitiveCLM hL).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Multiplication by the H¹ representative c + primitive(gradient).
The bounded bilinear map is defined on all raw pairs, including nonzero traces. -/
def weakSliceProduct {L : ℝ} (hL : 0 ≤ L) :
    (IntervalL2 L × IntervalL2 L) →L[ℝ] IntervalL2 L →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (weakSliceConstant hL) +
    (spatialProductCLM hL).comp (ContinuousLinearMap.snd ℝ _ _)

theorem weakSliceProduct_ae {L : ℝ} (hL : 0 < L) (y d v : IntervalL2 L)
    (hw : HasIntervalWeakDeriv L y d) :
    ⇑(weakSliceProduct hL.le (y,d) v) =ᵐ[intervalMeasure L] fun x => y x*v x := by
  let c := weakSliceConstant hL.le (y,d)
  change ⇑(c • v + primitiveProduct hL.le d v) =ᵐ[intervalMeasure L] _
  filter_upwards [Lp.coeFn_add (c • v) (primitiveProduct hL.le d v),Lp.coeFn_smul c v,
    primitiveProduct_ae hL.le d v,primitiveCLM_ae hL.le d,sobolevProfile_ae hL y d hw,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hadd hsmul hp hprim hy hx
  change y x = c*1+ integralAt (projIcc 0 L hL.le x) d at hy
  rw [mul_one,integralAt_eq,projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)] at hy
  simp only [hadd,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,hp,hprim,hy,add_mul]

theorem weakPair_memLp {L T : ℝ} {y g : ℝ → IntervalL2 L}
    (hy : MemLp y 2 (intervalMeasure T)) (hg : MemLp g 2 (intervalMeasure T)) :
    MemLp (fun t => (y t,g t)) 2 (intervalMeasure T) := by
  apply (hy.norm.add hg.norm).mono (hy.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  apply ae_of_all; intro t
  change max ‖y t‖ ‖g t‖ ≤ ‖‖y t‖+‖g t‖‖
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

def weakH1Product {L T : ℝ} (hL : 0 ≤ L) {y g : ℝ → IntervalL2 L}
    (hy : MemLp y 2 (intervalMeasure T)) (hg : MemLp g 2 (intervalMeasure T)) : KdVForcing L T :=
  (weakSliceProduct hL).holderL (intervalMeasure T) 2 2 1 (weakPair_memLp hy hg).toLp hg.toLp

theorem weakH1Product_ae {L T : ℝ} (hL : 0 < L) {y g : ℝ → IntervalL2 L}
    (hy : MemLp y 2 (intervalMeasure T)) (hg : MemLp g 2 (intervalMeasure T))
    (hw : ∀ᵐ t ∂intervalMeasure T, HasIntervalWeakDeriv L (y t) (g t)) :
    ∀ᵐ t ∂intervalMeasure T, ⇑(weakH1Product hL.le hy hg t) =ᵐ[intervalMeasure L] fun x => y t x*g t x := by
  let B := weakSliceProduct hL.le
  let U := (weakPair_memLp hy hg).toLp
  let V := hg.toLp
  filter_upwards [B.coeFn_holder (r := 1) U V,(weakPair_memLp hy hg).coeFn_toLp,hg.coeFn_toLp,hw] with t h u v e
  change weakH1Product hL.le hy hg t = B (U t) (V t) at h
  change U t = (y t,g t) at u
  change V t = g t at v
  rw [h,u,v]
  exact weakSliceProduct_ae hL _ _ _ e

/-- Time Hölder and the unrestricted one-dimensional Sobolev representative
give a finite L¹_t L²_x norm controlled by the L²_t H¹_x data. -/
theorem weakH1Product_bound {L T : ℝ} (hL : 0 ≤ L) {y g : ℝ → IntervalL2 L}
    (hy : MemLp y 2 (intervalMeasure T)) (hg : MemLp g 2 (intervalMeasure T)) :
    ‖weakH1Product hL hy hg‖ ≤ ‖weakSliceProduct hL‖*‖(weakPair_memLp hy hg).toLp‖*‖hg.toLp‖ := by
  let B := weakSliceProduct hL
  let M := B.holderL (intervalMeasure T) 2 2 1
  exact (M.le_opNorm₂ _ _).trans (by gcongr; exact B.norm_holderL_le)

theorem weakIdentity_iff_forced_of_h1 {L T : ℝ} (hL : 0 < L) (d : NeumannData L T)
    {y g : ℝ → IntervalL2 L} (hy : MemLp y 2 (intervalMeasure T)) (hg : MemLp g 2 (intervalMeasure T))
    (hw : ∀ᵐ t ∂intervalMeasure T, HasIntervalWeakDeriv L (y t) (g t)) :
    WeakIdentity L T d.1 d.2 y g ↔ ForcedWeak L T d (-(weakH1Product hL.le hy hg)) y := by
  let P := weakH1Product hL.le hy hg
  have hn : ∀ᵐ t ∂intervalMeasure T, ⇑((-P) t) =ᵐ[intervalMeasure L] fun x => -(y t x*g t x) := by
    filter_upwards [Lp.coeFn_neg P,weakH1Product_ae hL hy hg hw] with t ht he
    change (-P) t = -(P t) at ht
    rw [ht]
    filter_upwards [Lp.coeFn_neg (P t),he] with x hx hp
    rw [hx]; exact congrArg Neg.neg hp
  have e (φ : SpaceTimeField) :
      (∫ t, ∫ x, y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
        + (-P) t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
      (∫ t, ∫ x, y t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
        - y t x*g t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hn] with t ht
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]; ring
  constructor <;> intro h φ hφ
  · rw [e φ]; exact h φ hφ
  · rw [←e φ]; exact h φ hφ

end KdV
