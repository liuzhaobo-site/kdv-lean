module
public import KdV.Lift.Reflection
public import KdV.Lift.ClassicalLift

@[expose] public section
namespace KdV.Lift
open Set

/-- Classical jets needed on the physical closed rectangle. All derivatives
are one-sided at its edges. There are no conditions away from the cylinder. -/
structure CylinderSource (L T : ℝ) where
  y : ℝ → ℝ → ℝ
  yt : ℝ → ℝ → ℝ
  y₁ : ℝ → ℝ → ℝ
  y₂ : ℝ → ℝ → ℝ
  y₃ : ℝ → ℝ → ℝ
  contY : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ Icc 0 L)
  contT : ContinuousOn (Function.uncurry yt) (Icc 0 T ×ˢ Icc 0 L)
  contX : ContinuousOn (Function.uncurry y₁) (Icc 0 T ×ˢ Icc 0 L)
  contXX : ContinuousOn (Function.uncurry y₂) (Icc 0 T ×ˢ Icc 0 L)
  time : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s => y s x) (yt t x) (Icc 0 T) t
  space : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
    HasDerivWithinAt (y t) (y₁ t x) (Icc 0 L) x ∧
    HasDerivWithinAt (y₁ t) (y₂ t x) (Icc 0 L) x ∧
    HasDerivWithinAt (y₂ t) (y₃ t x) (Icc 0 L) x
  left : ∀ t ∈ Icc 0 T, y t 0 = 0
  kdv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, yt t x + y₁ t x + y₃ t x + y t x*y₁ t x = 0

noncomputable def rectExtend (L T : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  reflect T (fun s => reflect L (f s) x) t

noncomputable def rectTimeRate (L T : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  mirrorScale T t * reflect L (g (mirror T t)) x

theorem rectExtend_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f : ℝ → ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) : rectExtend L T f t x = f t x := by
  rw [rectExtend,reflect_eq hT _ ht,reflect_eq hL _ hx]

theorem rectTimeRate_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f : ℝ → ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) : rectTimeRate L T f t x = f t x := by
  obtain ⟨_,hm,hs⟩ := mirror_inside hT ht
  rw [rectTimeRate,hs,hm,reflect_eq hL _ hx,one_mul]

private theorem sub_cont {L T : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L))
    (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (ma : ∀ s, a s ∈ Icc 0 T) (mb : ∀ s, b s ∈ Icc 0 L) :
    Continuous (fun p : ℝ×ℝ => f (a p.1) (b p.2)) :=
  hf.comp_continuous ((ca.comp continuous_fst).prodMk (cb.comp continuous_snd)) (fun _ => ⟨ma _,mb _⟩)

theorem rectExtend_continuous {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L)) :
    Continuous (Function.uncurry (rectExtend L T f)) := by
  have ck := clamp_continuous
  have mk := @mirror_continuous
  exact (continuous_const.mul ((continuous_const.mul (sub_cont f hf _ _ (ck _) (ck _)
    (clamp_mem hT.le) (clamp_mem hL.le))).sub (sub_cont f hf _ _ (ck _) (mk hL)
    (clamp_mem hT.le) (mirror_mem hL)))).sub ((continuous_const.mul (sub_cont f hf _ _
    (mk hT) (ck _) (mirror_mem hT) (clamp_mem hL.le))).sub (sub_cont f hf _ _ (mk hT) (mk hL)
    (mirror_mem hT) (mirror_mem hL)))

theorem rectTimeRate_continuous {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) :
    Continuous (Function.uncurry (rectTimeRate L T g)) :=
  ((mirrorScale_continuous hT).comp continuous_fst).mul ((continuous_const.mul (sub_cont g hg _ _
    (mirror_continuous hT) (clamp_continuous _) (mirror_mem hT) (clamp_mem hL.le))).sub
    (sub_cont g hg _ _ (mirror_continuous hT) (mirror_continuous hL) (mirror_mem hT) (mirror_mem hL)))

theorem rectExtend_time {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f g : ℝ → ℝ → ℝ)
    (hd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s => f s x) (g t x) (Icc 0 T) t)
    (t x : ℝ) : HasDerivAt (fun s => rectExtend L T f s x) (rectTimeRate L T g t x) t := by
  apply reflect_derivative hT (fun s => reflect L (f s) x) (fun s => reflect L (g s) x)
  intro s hs
  exact ((hd s hs _ (clamp_mem hL.le x)).const_mul 2).sub (hd s hs _ (mirror_mem hL x))

theorem rectExtend_space {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f g : ℝ → ℝ → ℝ)
    (hd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (f t) (g t x) (Icc 0 L) x)
    (t x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt (rectExtend L T f t) (rectExtend L T g t x) x := by
  have d (s) (hs : s ∈ Icc 0 T) : HasDerivAt (reflect L (f s)) (reflect L (g s) x) x := by
    obtain ⟨_,hm,hsc⟩ := mirror_inside hL hx
    simpa only [hm,hsc,one_mul,reflect_eq hL _ hx] using reflect_derivative hL _ _ (hd s hs) x
  exact ((d _ (clamp_mem hT.le t)).const_mul 2).sub (d _ (mirror_mem hT t))

noncomputable def CylinderSource.extend {L T : ℝ} (Y : CylinderSource L T) (hL : 0 < L)
    (hT : 0 < T) : ClassicalSource L T where
  y := rectExtend L T Y.y
  yt := rectTimeRate L T Y.yt
  y₁ := rectExtend L T Y.y₁
  y₂ := rectExtend L T Y.y₂
  y₃ := rectExtend L T Y.y₃
  contY := rectExtend_continuous hL hT _ Y.contY
  contT := rectTimeRate_continuous hL hT _ Y.contT
  contX := rectExtend_continuous hL hT _ Y.contX
  contXX := rectExtend_continuous hL hT _ Y.contXX
  time := rectExtend_time hL hT _ _ Y.time
  space t x hx := ⟨rectExtend_space hL hT _ _ (fun s hs ξ hξ => (Y.space s hs ξ hξ).1) t x hx,
    rectExtend_space hL hT _ _ (fun s hs ξ hξ => (Y.space s hs ξ hξ).2.1) t x hx,
    rectExtend_space hL hT _ _ (fun s hs ξ hξ => (Y.space s hs ξ hξ).2.2) t x hx⟩
  left t ht := by rw [rectExtend_eq hL hT _ ht ⟨le_rfl,hL.le⟩,Y.left t ht]
  kdv t ht x hx := by
    simpa only [rectExtend_eq hL hT _ ht hx,rectTimeRate_eq hL hT _ ht hx] using Y.kdv t ht x hx

def ClassicalSource.restrict {L T : ℝ} (Y : ClassicalSource L T) : CylinderSource L T where
  y := Y.y
  yt := Y.yt
  y₁ := Y.y₁
  y₂ := Y.y₂
  y₃ := Y.y₃
  contY := Y.contY.continuousOn
  contT := Y.contT.continuousOn
  contX := Y.contX.continuousOn
  contXX := Y.contXX.continuousOn
  time t _ x _ := (Y.time t x).hasDerivWithinAt
  space t _ x hx := ⟨(Y.space t x hx).1.hasDerivWithinAt,(Y.space t x hx).2.1.hasDerivWithinAt,
    (Y.space t x hx).2.2.hasDerivWithinAt⟩
  left := Y.left
  kdv := Y.kdv

end KdV.Lift
