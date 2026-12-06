module
public import KdV.Control.PreparedTrajectory

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace KdV

/-- The extension by zero of a history across its joining time. -/
def pastPart {E : Type*} [Zero E] (b : ℝ) (g : ℝ → E) (t : ℝ) : E := if t ≤ b then g t else 0

private theorem pastPart_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {g d : ℝ → E} (h : ∀ t, HasDerivAt g (d t) t) (hg : g b = 0) (hd : d b = 0) (t : ℝ) :
    HasDerivAt (pastPart b g) (pastPart b d t) t := by
  rcases lt_trichotomy t b with ht | he | ht
  · rw [pastPart,ite_eq_left ht.le]
    apply (h t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs using ite_eq_left hs.le
  · subst t
    rw [pastPart,ite_eq_left le_rfl,hd]
    have h₁ : HasDerivWithinAt (pastPart b g) 0 (Iic b) b := by
      rw [← hd]
      apply (h b).hasDerivWithinAt.congr_of_mem _ (show b ∈ Iic b from le_rfl)
      exact fun s hs => ite_eq_left hs
    have h₂ : HasDerivWithinAt (pastPart b g) 0 (Ici b) b := by
      apply (hasDerivAt_const b (0:E)).hasDerivWithinAt.congr_of_mem _ (show b ∈ Ici b from le_rfl)
      intro s hs
      rcases eq_or_lt_of_le (show b ≤ s from hs) with he | hs
      · subst s
        simpa only [pastPart,ite_eq_left le_rfl] using hg
      · exact ite_eq_right hs.not_ge
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using h₁.union h₂
  · rw [pastPart,ite_eq_right ht.not_ge]
    apply (hasDerivAt_const t (0:E)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs using ite_eq_right hs.not_ge

/-- Order-two matching of the value and derivatives is enough to extend a
Banach-valued forcing by zero as a C² coefficient on the entire real line. -/
theorem pastPart_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {g : ℝ → E} (h : ContDiff ℝ 2 g)
    (hz : g b = 0 ∧ deriv g b = 0 ∧ deriv (deriv g) b = 0) : ContDiff ℝ 2 (pastPart b g) := by
  have h' : ContDiff ℝ 1 (deriv g) := h.deriv' 
  have d := pastPart_hasDerivAt (fun t => ((h.differentiable (by norm_num)) t).hasDerivAt) hz.1 hz.2.1
  have d' := pastPart_hasDerivAt (fun t => ((h'.differentiable (by norm_num)) t).hasDerivAt) hz.2.1 hz.2.2
  have e : deriv (pastPart b g) = pastPart b (deriv g) := funext (fun t => (d t).deriv)
  have e' : deriv (pastPart b (deriv g)) = pastPart b (deriv (deriv g)) := funext (fun t => (d' t).deriv)
  change ContDiff ℝ (1+1) _
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (d t).differentiableAt,by simp,?_⟩
  rw [e,contDiff_one_iff_deriv,e']
  refine ⟨fun t => (d' t).differentiableAt,?_⟩
  exact (h'.continuous_deriv_one).if_le continuous_const continuous_id continuous_const
    (fun t ht => by change t=b at ht; simpa [ht] using hz.2.2)

private def dtBody (f : ℝ → ℝ → ℝ) (t x : ℝ) := deriv (fun v => f v x) t

private theorem dtBody_smooth {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dtBody f)) := by
  let U := fun (p : ℝ × ℝ) (v : ℝ) => f v p.2
  have hU : ContDiff ℝ ∞ (Function.uncurry U) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have d := hU.fderiv_apply (n := ∞) (g := Prod.fst) (k := fun _ => (1:ℝ)) contDiff_fst contDiff_const (by simp)
  exact d

private theorem fieldState_hasDerivAt_of_smooth {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    HasDerivAt (fieldState hL f hf.continuous)
      (fieldState hL (fun s x => deriv (fun v => f v x) s) (dtBody_smooth hf).continuous t) t := by
  apply (profileToLp (E := ℝ) hL).hasFDerivAt.comp_hasDerivAt (f := fieldProfile L f hf.continuous) (f' := fieldProfile L (dtBody f) (dtBody_smooth hf).continuous t) t
  apply Lift.profile_hasDerivAt (G := fieldProfile L (dtBody f) (dtBody_smooth hf).continuous)
  · exact (dtBody_smooth hf).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro s x
    change HasDerivAt (fun v => f v x) (deriv (fun v => f v x) s) s
    have hs : ContDiff ℝ ∞ (fun v => f v x) := hf.comp (contDiff_id.prodMk contDiff_const)
    exact (hs.differentiable (by simp) s).hasDerivAt

private theorem fieldState_of_zero {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {b : ℝ} (hz : ∀ x ∈ Icc 0 L, f b x = 0) :
    fieldState hL f hf b = 0 := by
  have h : fieldProfile L f hf b = 0 := ContinuousMap.ext (fun x => hz x x.property)
  exact (congrArg (profileToLp hL) h).trans (map_zero _)

/-- A smooth scalar forcing with two vanishing pointwise time derivatives
gives a global C² zero-extended curve in the physical spatial L² space. -/
theorem pastFieldState_contDiff_two {L b : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hz : ∀ x ∈ Icc 0 L,
      f b x = 0 ∧ deriv (fun t => f t x) b = 0 ∧ deriv (deriv (fun t => f t x)) b = 0) :
    ContDiff ℝ 2 (pastPart b (fieldState hL f hf.continuous)) := by
  let f₁ := dtBody f
  let h₁ := dtBody_smooth hf
  let h₂ := dtBody_smooth h₁
  have d := fieldState_hasDerivAt_of_smooth hL hf
  have d' := fieldState_hasDerivAt_of_smooth hL h₁
  let g := fieldState hL f hf.continuous
  let g₁ := fieldState hL f₁ h₁.continuous
  let g₂ := fieldState hL (dtBody f₁) h₂.continuous
  have e : deriv g = g₁ := funext (fun t => (d t).deriv)
  have e' : deriv g₁ = g₂ := funext (fun t => (d' t).deriv)
  apply pastPart_contDiff_two
  · change ContDiff ℝ (1+1) g
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun t => (d t).differentiableAt,by simp,?_⟩
    rw [e,contDiff_one_iff_deriv,e']
    exact ⟨fun t => (d' t).differentiableAt,fieldState_continuous hL _ _⟩
  · change g b = 0 ∧ deriv g b = 0 ∧ deriv (deriv g) b = 0
    rw [e,e']
    exact ⟨fieldState_of_zero hL hf.continuous (fun x hx => (hz x hx).1),
      fieldState_of_zero hL h₁.continuous (fun x hx => (hz x hx).2.1),
      fieldState_of_zero hL h₂.continuous (fun x hx => (hz x hx).2.2)⟩


/-- The spatial L² profile of a jointly continuous scalar forcing with
amplitude parameter a and time t. -/
def bodyState {L : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2)) (a : ℝ) :
    ℝ → IntervalL2 L :=
  fieldState hL (Q a) (hc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))

theorem bodyState_ae {L : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2)) (a t : ℝ) :
    ⇑(bodyState hL Q hc a t) =ᵐ[intervalMeasure L] Q a t := fieldState_ae hL _ _ t

theorem bodyState_cont {L : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2)) :
    Continuous (Function.uncurry (bodyState hL Q hc)) := by
  apply (profileToLp hL).continuous.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem bodyState_zero {L : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2)) {a t : ℝ}
    (h : ∀ x ∈ Icc 0 L, Q a t x = 0) : bodyState hL Q hc a t = 0 := fieldState_of_zero hL _ h

theorem pastBodyState_contDiff_two {L b : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2)) (a : ℝ)
    (hz : ∀ x ∈ Icc 0 L, let q := fun t => Q a t x
      q b = 0 ∧ deriv q b = 0 ∧ deriv (deriv q) b = 0) :
    ContDiff ℝ 2 (pastPart b (bodyState hL Q hs.continuous a)) := by
  have ha : ContDiff ℝ ∞ (Function.uncurry (Q a)) :=
    hs.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  exact pastFieldState_contDiff_two hL ha hz

theorem pastBodyState_cont {L b : ℝ} (hL : 0 ≤ L) (Q : ℝ → ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2))
    (hz : ∀ a x, x ∈ Icc 0 L → Q a b x = 0) :
    Continuous (fun p : ℝ×ℝ => pastPart b (bodyState hL Q hc p.1) p.2) := by
  apply (bodyState_cont hL Q hc).if_le continuous_const continuous_snd continuous_const
  intro p h
  exact bodyState_zero hL Q hc (fun x hx => by simpa only [h] using hz p.1 x hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At zero temporal shift joint continuity controls the full time Lp norm
as the amplitude varies. -/
theorem shiftedLp_zeroShift_cont {T : ℝ} (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)]
    (g : ℝ → ℝ → E) (hc : Continuous (Function.uncurry g)) :
    Continuous (fun a => shiftedLp hT p (g a) (hc.comp (continuous_const.prodMk continuous_id)) 0) := by
  apply (segmentLpCLM (E := E) hT p).continuous.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).add continuous_const))

theorem shiftedLp_zeroShift_norm_tendsto_zero {T : ℝ} (hT : 0 ≤ T) (p : ENNReal) [Fact (1 ≤ p)]
    (g : ℝ → ℝ → E) (hc : Continuous (Function.uncurry g)) (hz : ∀ t ∈ Icc 0 T, g 0 t = 0) :
    Tendsto (fun a => ‖shiftedLp hT p (g a) (hc.comp (continuous_const.prodMk continuous_id)) 0‖)
      (𝓝 0) (𝓝 0) := by
  have h : shiftedProfile T (g 0) (hc.comp (continuous_const.prodMk continuous_id)) 0 = 0 := by
    apply ContinuousMap.ext; intro t
    change g 0 ((t:ℝ)+0) = 0
    simpa only [add_zero] using hz t t.property
  have e : shiftedLp hT p (g 0) (hc.comp (continuous_const.prodMk continuous_id)) 0 = 0 :=
    (congrArg (segmentLpCLM (E := E) hT p) h).trans (map_zero _)
  simpa only [e,norm_zero] using ((shiftedLp_zeroShift_cont hT p g hc).norm.continuousAt (x := 0)).tendsto

/-- Both the complete manufactured force and its extension by zero after the
join converge to zero in the actual L¹(time;L²(space)) norm. -/
theorem bodyForcings_tendsto_zero {L T b : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (Q : ℝ → ℝ → ℝ → ℝ) (hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Q p.1.1 p.1.2 p.2))
    (hj : ∀ a x, x ∈ Icc 0 L → Q a b x = 0)
    (hz : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, Q 0 t x = 0) :
    let g := bodyState hL Q hc
    let gc := bodyState_cont hL Q hc
    let gpc := pastBodyState_cont hL Q hc hj
    Tendsto (fun a => ‖shiftedLp hT 1 (g a) (gc.comp (continuous_const.prodMk continuous_id)) 0‖)
      (𝓝 0) (𝓝 0) ∧
    Tendsto (fun a => ‖shiftedLp hT 1 (pastPart b (g a)) (gpc.comp (continuous_const.prodMk continuous_id)) 0‖)
      (𝓝 0) (𝓝 0) := by
  dsimp only
  have z : ∀ t ∈ Icc 0 T, bodyState hL Q hc 0 t = 0 := fun t ht => bodyState_zero hL Q hc (hz t ht)
  refine ⟨shiftedLp_zeroShift_norm_tendsto_zero hT 1 _ (bodyState_cont hL Q hc) z,?_⟩
  apply shiftedLp_zeroShift_norm_tendsto_zero hT 1 (fun a => pastPart b (bodyState hL Q hc a)) (pastBodyState_cont hL Q hc hj)
  exact fun t ht => by simp [pastPart,z t ht]

end KdV
