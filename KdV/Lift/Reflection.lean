module
public import KdV.Lift.Extension
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace KdV.Lift

open Set

noncomputable def clamp (T s : ℝ) : ℝ := max 0 (min T s)
noncomputable def mirror (T s : ℝ) : ℝ :=
  let c := clamp T s
  c + (c-s)*T/(T+|c-s|)
noncomputable def mirrorScale (T s : ℝ) : ℝ :=
  let c := clamp T s
  T^2 / (T+|c-s|)^2

theorem clamp_continuous (T : ℝ) : Continuous (clamp T) := by unfold clamp; fun_prop
theorem mirror_continuous {T : ℝ} (hT : 0 < T) : Continuous (mirror T) := by
  unfold mirror
  have c := clamp_continuous T
  fun_prop (disch := intro s; positivity)
theorem mirrorScale_continuous {T : ℝ} (hT : 0 < T) : Continuous (mirrorScale T) := by
  unfold mirrorScale
  have c := clamp_continuous T
  fun_prop (disch := intro s; positivity)

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem on_left {T t : ℝ} (hT : 0 < T) (h : t ≤ 0) :
    clamp T t = 0 ∧ mirror T t = (-t)*T/(T-t) ∧ mirrorScale T t = T^2/(T-t)^2 := by
  have hc : clamp T t = 0 := by simp [clamp, min_eq_right (h.trans hT.le),max_eq_left h]
  simp [mirror,mirrorScale,hc,abs_of_nonneg (neg_nonneg.mpr h),sub_eq_add_neg]
private theorem on_right {T t : ℝ} (hT : 0 < T) (h : T ≤ t) :
    clamp T t = T ∧ mirror T t = T^2/t ∧ mirrorScale T t = T^2/t^2 := by
  have hc : clamp T t = T := by simp [clamp,min_eq_left h,max_eq_right hT.le]
  have ha : |T-t| = t-T := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [mirror,mirrorScale,hc,ha,show T+(t-T)=t by ring]
  refine ⟨rfl,?_,rfl⟩
  field_simp [(hT.trans_le h).ne']
  ring
theorem mirror_inside {T t : ℝ} (hT : 0 < T) (h : t ∈ Icc 0 T) :
    clamp T t = t ∧ mirror T t = t ∧ mirrorScale T t = 1 := by
  have hc : clamp T t = t := by simp [clamp,min_eq_right h.2,max_eq_right h.1]
  simp [hc,mirror,mirrorScale,hT.ne']
theorem mirror_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : mirror T t ∈ Icc 0 T := by
  rcases le_or_gt t 0 with h|h
  · rw [(on_left hT h).2.1]
    have hd : 0 < T-t := by linarith
    exact ⟨div_nonneg (mul_nonneg (neg_nonneg.mpr h) hT.le) hd.le,
      (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg T])⟩
  · rcases le_or_gt T t with hh|hh
    · rw [(on_right hT hh).2.1]
      exact ⟨by positivity,(div_le_iff₀ h).mpr (by nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hh)])⟩
    · rw [(mirror_inside hT ⟨h.le,hh.le⟩).2.1]; exact ⟨h.le,hh.le⟩

noncomputable def reflect (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  2*f (clamp T t) - f (mirror T t)

theorem reflect_eq {T t : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (ht : t ∈ Icc 0 T) :
    reflect T f t = f t := by
  obtain ⟨c,m,_⟩ := mirror_inside hT ht
  rw [reflect,c,m]; ring

/-- Extend first-order one-sided time derivatives from a closed interval
to the real line by a bounded reflection; only values inside the segment
are used. -/
theorem reflect_derivative {T : ℝ} (hT : 0 < T) (f g : ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) (t : ℝ) :
    HasDerivAt (reflect T f) (mirrorScale T t * g (mirror T t)) t := by
  have outside (s : Set ℝ) (e : ℝ) (R : ℝ → ℝ) (r' : ℝ)
      (hc : ∀ v ∈ s, clamp T v = e) (hr : ∀ v ∈ s, mirror T v = R v)
      (hs : t ∈ s) (dr : HasDerivAt R r' t)
      (hscale : mirrorScale T t = -r') :
      HasDerivWithinAt (reflect T f) (mirrorScale T t*g (mirror T t)) s t := by
    have hm : MapsTo R s (Icc 0 T) := fun v hv => hr v hv ▸ mirror_mem hT v
    have d := (hf (R t) (hm hs)).scomp t dr.hasDerivWithinAt hm
    have H := d.const_sub (2*f e)
    rw [hscale,hr t hs,neg_mul]
    apply H.congr_of_mem _ hs
    intro v hv
    simp [reflect,hc v hv,hr v hv]
  have l : HasDerivWithinAt (reflect T f) (mirrorScale T t*g (mirror T t)) (Iic 0) t := by
    by_cases ht : t ≤ 0
    · have hd : T-t ≠ 0 := by linarith
      have d := (((hasDerivAt_id t).neg.mul_const T).div
        ((hasDerivAt_id t).const_sub T) hd)
      refine outside _ 0 _ _ (fun v hv => (on_left hT hv).1) (fun v hv => (on_left hT hv).2.1)
        ht d ?_
      rw [(on_left hT ht).2.2]
      dsimp
      field_simp
      ring
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa using ht
  have r : HasDerivWithinAt (reflect T f) (mirrorScale T t*g (mirror T t)) (Ici T) t := by
    by_cases ht : T ≤ t
    · have hn := (hT.trans_le ht).ne'
      have d := (hasDerivAt_const t (T^2)).div (hasDerivAt_id t) hn
      refine outside _ T _ _ (fun v hv => (on_right hT hv).1) (fun v hv => (on_right hT hv).2.1)
        ht d ?_
      rw [(on_right hT ht).2.2]
      dsimp
      ring
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa using ht
  have i : HasDerivWithinAt (reflect T f) (mirrorScale T t*g (mirror T t)) (Icc 0 T) t := by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨_,hm,hs⟩ := mirror_inside hT ht
      rw [hs,hm,one_mul]
      exact (hf t ht).congr_of_mem (fun s h => reflect_eq hT f h) ht
    · apply HasFDerivWithinAt.of_notMem_closure
      rwa [isClosed_Icc.closure_eq]
  apply hasDerivWithinAt_univ.mp
  have H := (l.hasFDerivWithinAt.union i.hasFDerivWithinAt).union r.hasFDerivWithinAt
  rwa [Iic_union_Icc_eq_Iic hT.le,Iic_union_Ici] at H

end KdV.Lift
