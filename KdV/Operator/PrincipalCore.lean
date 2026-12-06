module
public import KdV.Operator.PrincipalGraph

@[expose] public section
noncomputable section
namespace KdV
open Set Filter
open scoped Topology

private def mollifier {L : ℝ} (hc : Critical L) (k : ℕ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  ((k:ℝ)+1) • kdVAxisResolvent hc ((k:ℝ)+1)

private theorem mollifier_bound {L : ℝ} (hc : Critical L) (k : ℕ) (x : IntervalCL2 L) :
    ‖mollifier hc k x‖ ≤ ‖x‖ := by
  let t : ℝ := k+1
  have ht : 0<t := by dsimp [t]; positivity
  change ‖t • kdVAxisResolvent hc t x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t*((1/t)*‖x‖) := by gcongr; exact ((kdVAxisResolvent hc t).le_opNorm _).trans (by gcongr; exact (kdVAxisResolvent_positive hc ht).1)
    _ = _ := by field_simp

private theorem mollifier_limit {L : ℝ} (hc : Critical L) (x : IntervalCL2 L) :
    Tendsto (fun k => mollifier hc k x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨y,⟨f,hy⟩,hxy⟩ := (complexGraph_closed_dense hc).2.exists_dist_lt x (show 0<ε/4 by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*‖f‖/ε)
  refine ⟨N,fun k hk => ?_⟩
  let t : ℝ := k+1
  have ht : 0<t := by dsimp [t]; positivity
  have eq : kdVAxisResolvent hc t (f+t • y) = y := by
    apply Eq.symm
    apply ((kdVAxisResolvent_positive hc ht).2 ..).mp
    simpa only [add_sub_cancel_right] using hy
  rw [map_add,ContinuousLinearMap.map_smul_of_tower] at eq
  have hd : dist (mollifier hc k y) y ≤ ‖f‖/t := by
    change dist (t • kdVAxisResolvent hc t y) y ≤ _
    rw [dist_eq_norm,show t • kdVAxisResolvent hc t y-y = -(kdVAxisResolvent hc t f) by abel_nf at eq ⊢; grind,norm_neg]
    exact ((kdVAxisResolvent hc t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (kdVAxisResolvent_positive hc ht).1 (norm_nonneg f)).trans_eq (by ring))
  have hs : ‖f‖/t < ε/2 := by
    apply (div_lt_iff₀ ht).mpr
    have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
    have hi : 2*‖f‖ < ε*t := by dsimp [t]; nlinarith [(div_lt_iff₀ he).mp hN,mul_le_mul_of_nonneg_left hNk he.le]
    linarith
  have hc' : dist (mollifier hc k x) (mollifier hc k y) ≤ dist x y := by
    simpa only [dist_eq_norm,← map_sub] using (mollifier_bound hc k (x-y))
  have H := dist_triangle4 (mollifier hc k x) (mollifier hc k y) y x
  rw [dist_comm y x] at H
  linarith

private theorem mollifier_pow_limit {L : ℝ} (hc : Critical L) (m : ℕ) (x : IntervalCL2 L) :
    Tendsto (fun k => (mollifier hc k ^ m) x) atTop (𝓝 x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u := fun k => (mollifier hc k ^ m) x
    have hd : Tendsto (fun k => mollifier hc k (u k-x)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun k => mollifier_bound hc k (u k-x))
      simpa only [sub_self,norm_zero] using (ih.sub (tendsto_const_nhds (x := x))).norm
    simpa only [map_sub,sub_add_cancel,zero_add,pow_succ',mul_apply_eq_comp] using hd.add (mollifier_limit hc x)

private theorem complexify_commutes {L : ℝ} {U V : IntervalL2 L →L[ℝ] IntervalL2 L}
    (h : ∀ x, U (V x) = V (U x)) : Commute (complexify U) (complexify V) := by
  ext1 x
  apply complex_ext <;> simp only [mul_apply_eq_comp,(complexify_parts ..).1,(complexify_parts ..).2,h]

private theorem commutes_shift {L : ℝ} (R : ShiftFamily L) {B : IntervalL2 L →L[ℝ] IntervalL2 L}
    (h : ∀x,B (R.G x) = R.G (B x)) {t : ℝ} (ht : 0<t) (x) : B (R.K t x) = R.K t (B x) := by
  have H := congrArg B (R.right ht x)
  rw [map_add,map_smul,h] at H
  exact (R.left ht _).symm.trans (congrArg (R.K t) H)

set_option maxHeartbeats 1200000 in
/-- For every integer `m`, the regularized graph `(B x = A^(-m)y)` is
the closure of the graph on the ordinary iterate domain, parametrized by
`x=A^(-m)f, y=Bf`. This applies to the negative-power integral used below. -/
theorem kdV_regularized_core {L : ℝ} (hc : Critical L) (m : ℕ) (β : ℝ) (hb : β ∈ Ioo 0 1) :
    closure (range (fun f : IntervalCL2 L => ((kdVAxisResolvent hc 0 ^ m) f,kdVNegativeFraction hc β f))) =
      {p : IntervalCL2 L × IntervalCL2 L | kdVNegativeFraction hc β p.1 = (kdVAxisResolvent hc 0 ^ m) p.2} := by
  obtain ⟨R⟩ := shifts_exist hc
  let B := kdVNegativeFraction hc β
  let G := kdVAxisResolvent hc 0
  have hα : 1-β ∈ Ioo 0 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have hBG : Commute B G := by
    dsimp only [B,G]; rw [R.negativeFraction_eq hc hb,R.axis_zero_eq hc]
    exact complexify_commutes (R.regularized_commute hα)
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_eq (B.continuous.comp continuous_fst) ((G^m).continuous.comp continuous_snd))
    rintro _ ⟨f,rfl⟩
    exact DFunLike.congr_fun (hBG.pow_right m).eq f
  · rintro ⟨x,y⟩ (H : B x = (G^m) y)
    apply mem_closure_of_tendsto ((mollifier_pow_limit hc m x).prodMk_nhds (mollifier_pow_limit hc m y))
    apply Eventually.of_forall
    intro k
    let t : ℝ := k+1
    have ht : 0<t := by dsimp [t]; positivity
    let V := t • complexify (R.K t)
    have hVG : Commute V G := by
      dsimp only [G,V]; rw [R.axis_zero_eq hc]
      have h := complexify_commutes (R.commute ht)
      ext1 f
      change t • complexify (R.K t) (complexify R.G f) = complexify R.G (t • complexify (R.K t) f)
      rw [ContinuousLinearMap.map_smul_of_tower]
      exact congrArg (t • ·) (DFunLike.congr_fun h.eq f)
    have hBV : Commute B V := by
      dsimp only [B,V]; rw [R.negativeFraction_eq hc hb]
      have h := complexify_commutes (commutes_shift R (R.regularized_commute hα) ht)
      ext1 f
      change complexify (R.regularizedPower (1-β)) (t • complexify (R.K t) f) = t • complexify (R.K t) (complexify (R.regularizedPower (1-β)) f)
      rw [ContinuousLinearMap.map_smul_of_tower]
      exact congrArg (t • ·) (DFunLike.congr_fun h.eq f)
    have hJ : mollifier hc k = G*V := by
      ext1 f
      change t • kdVAxisResolvent hc t f = kdVAxisResolvent hc 0 (t • complexify (R.K t) f)
      rw [R.axis_eq hc ht,R.axis_zero_eq hc,ContinuousLinearMap.map_smul_of_tower]
      congr 1
      apply complex_ext <;> simp only [(complexify_parts ..).1,(complexify_parts ..).2,ShiftFamily.resolvent,ContinuousLinearMap.comp_apply]
    have eqG : G^m * V^m = (mollifier hc k)^m := (hVG.symm.mul_pow m).symm.trans (congrArg (· ^ m) hJ.symm)
    refine ⟨(V^m) x,Prod.ext (DFunLike.congr_fun eqG x) ?_⟩
    calc
      B ((V^m) x) = (V^m) (B x) := DFunLike.congr_fun (hBV.pow_right m).eq x
      _ = (V^m) ((G^m) y) := congrArg (V^m) H
      _ = (G^m) ((V^m) y) := DFunLike.congr_fun ((hVG.pow_left m).pow_right m).eq y
      _ = _ := DFunLike.congr_fun eqG y

/-- Balakrishnan's positive-power formula on the ordinary iterate domain.
The graph closure below quantifies over all complex states and outputs. -/
def kdVBalakrishnanCore {L : ℝ} (hc : Critical L) (m : ℕ) (α : ℝ) :
    Set (IntervalCL2 L × IntervalCL2 L) :=
  {p | ∃ f, KdVComplexIterate L m p.1 f ∧ p.2 = (Real.sin (Real.pi*α)/Real.pi) •
    ∫ t in Ioi 0, t^(α-1) • kdVAxisResolvent hc t f}

theorem kdVPrincipalGraph_eq_balakrishnan_closure {L : ℝ} (hc : Critical L) {s : ℝ}
    (hs : 0≤s) (hn : s ≠ (⌊s⌋₊:ℝ)) :
    {p : IntervalCL2 L × IntervalCL2 L | KdVPrincipalGraph hc s p.1 p.2} =
      closure (kdVBalakrishnanCore hc (⌊s⌋₊+1) (s-⌊s⌋₊)) := by
  let α : ℝ := s-⌊s⌋₊
  let m := ⌊s⌋₊+1
  have hα : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm hn)),
    by dsimp [α]; linarith [Nat.lt_floor_add_one s]⟩
  have hb : 1-α ∈ Ioo 0 1 := ⟨by linarith [hα.2],by linarith [hα.1]⟩
  have act (f : IntervalCL2 L) : kdVNegativeFraction hc (1-α) f = (Real.sin (Real.pi*α)/Real.pi) •
      ∫ t in Ioi 0, t^(α-1) • kdVAxisResolvent hc t f := by
    rw [kdVNegativeFraction,show Real.pi*(1-α) = Real.pi-Real.pi*α by ring,Real.sin_pi_sub]
    have hi := kdVNegativeFraction_integrable hc hb
    rw [show -(1-α) = α-1 by ring] at hi ⊢
    simp only [smul_apply,ContinuousLinearMap.integral_apply hi]
  have E : kdVBalakrishnanCore hc m α = range (fun f : IntervalCL2 L =>
      ((kdVAxisResolvent hc 0 ^ m) f,kdVNegativeFraction hc (1-α) f)) := by
    ext p
    change (∃ f, KdVComplexIterate L m p.1 f ∧ _) ↔ _
    simp only [kdVComplexIterate_iff hc,← act]
    constructor
    · rintro ⟨f,hx,hy⟩; exact ⟨f,Prod.ext hx.symm hy.symm⟩
    · rintro ⟨f,rfl⟩; exact ⟨f,rfl,rfl⟩
  change _ = closure (kdVBalakrishnanCore hc m α)
  rw [E,kdV_regularized_core hc m _ hb]
  ext p
  simp only [mem_ofPred_eq,KdVPrincipalGraph,ite_eq_right hn,kdVComplexIterate_iff hc,α,m]

end KdV
