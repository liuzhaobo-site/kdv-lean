module
public import KdV.Control.WeakDerivativeGraph

@[expose] public section
noncomputable section
namespace KdV
open MeasureTheory Set

structure GreenDerivatives {L : ℝ} (hL : 0 ≤ L) (G : IntervalL2 L →L[ℝ] IntervalL2 L) where
  P : IntervalL2 L →L[ℝ] IntervalL2 L
  Q : IntervalL2 L →L[ℝ] IntervalL2 L
  D : IntervalL2 L →L[ℝ] IntervalL2 L
  first : ∀ f, HasIntervalWeakDeriv L (G f) (P f)
  second : ∀ f, HasIntervalWeakDeriv L (P f) (Q f)
  third : ∀ f, HasIntervalWeakDeriv L (Q f) (D f)
  sum : ∀ f, P f + D f = f
  traces : ∀ f, let v := flattenProfile hL (sobolevProfile hL (G f,P f))
                let p := flattenProfile hL (sobolevProfile hL (P f,Q f))
                v 0 = 0 ∧ v L = 0 ∧ p L = 0

theorem greenDerivatives_exist {L : ℝ} (hL : 0 < L) (G : IntervalL2 L →L[ℝ] IntervalL2 L)
    (hg : ∀ f, OperatorGraph L (G f) f) : Nonempty (GreenDerivatives hL.le G) := by
  have jets (f : IntervalL2 L) : ∃ p q d : IntervalL2 L,
      HasIntervalWeakDeriv L (G f) p ∧ HasIntervalWeakDeriv L p q ∧ HasIntervalWeakDeriv L q d ∧
      p+d = f ∧ (let v := flattenProfile hL.le (sobolevProfile hL.le (G f,p))
                 let s := flattenProfile hL.le (sobolevProfile hL.le (p,q))
                 v 0 = 0 ∧ v L = 0 ∧ s L = 0) := by
    obtain ⟨v,p,q,d,⟨_,mp,mq,md,dv,dp,dq⟩,hx,hf,cv,cp,h0,h1,h2⟩ :=
      (operatorGraph_iff_sobolev hL _ _).mp (hg f)
    let P : IntervalL2 L := mp.toLp
    let Q : IntervalL2 L := mq.toLp
    let D : IntervalL2 L := md.toLp
    have w1 : HasIntervalWeakDeriv L (G f) P := dv.congr_ae hx.symm mp.coeFn_toLp.symm
    have w2 : HasIntervalWeakDeriv L P Q := dp.congr_ae mp.coeFn_toLp.symm mq.coeFn_toLp.symm
    have w3 : HasIntervalWeakDeriv L Q D := dq.congr_ae mq.coeFn_toLp.symm md.coeFn_toLp.symm
    refine ⟨P,Q,D,w1,w2,w3,?_,?_⟩
    · apply Lp.ext
      exact (Lp.coeFn_add P D).trans ((mp.coeFn_toLp.add md.coeFn_toLp).trans (hf.mono fun _ h => h.symm))
    · have eqv := interval_trace_unique hL ((sobolevProfile_ae hL _ _ w1).symm.trans hx)
          ((sobolevProfile hL.le (G f,P)).continuous.comp continuous_projIcc).continuousOn cv
      have eqp := interval_trace_unique hL ((sobolevProfile_ae hL _ _ w2).symm.trans mp.coeFn_toLp)
          ((sobolevProfile hL.le (P,Q)).continuous.comp continuous_projIcc).continuousOn cp
      exact ⟨(eqv (left_mem_Icc.mpr hL.le)).trans h0,(eqv (right_mem_Icc.mpr hL.le)).trans h1,
        (eqp (right_mem_Icc.mpr hL.le)).trans h2⟩
  choose p q d hp hq hd hs hb using jets
  obtain ⟨P,hP⟩ := bounded_weakDerivative hL G (fun f => ⟨p f,hp f⟩)
  have eqP : ∀ f, P f = p f := fun f => Lp.ext ((hP f).unique (Lp.memLp _) (Lp.memLp _) (hp f))
  obtain ⟨Q,hQ⟩ := bounded_weakDerivative hL P (fun f => ⟨q f,eqP f ▸ hq f⟩)
  have eqQ : ∀ f, Q f = q f := fun f => Lp.ext ((hQ f).unique (Lp.memLp _) (Lp.memLp _) (eqP f ▸ hq f))
  let D := ContinuousLinearMap.id ℝ (IntervalL2 L) - P
  have eqD (f) : D f = d f := by
    change f - P f = _
    rw [eqP,sub_eq_iff_eq_add,add_comm,hs]
  exact ⟨⟨P,Q,D,hP,hQ,fun f => eqQ f ▸ eqD f ▸ hd f,
    fun f => eqP f ▸ eqD f ▸ hs f,fun f => eqP f ▸ eqQ f ▸ hb f⟩⟩

end KdV
