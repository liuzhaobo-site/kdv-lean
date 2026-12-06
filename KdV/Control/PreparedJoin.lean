module
public import KdV.Control.PreparedField
public import KdV.Control.ClassicalProfiles
public import KdV.Control.PreparedTrajectory

@[expose] public section
noncomputable section
namespace KdV
open Set MeasureTheory Filter
open scoped Topology

theorem fieldState_time_derivative {L : ℝ} (hL : 0 ≤ L) (Z : Moment.ClassicalField L) (t : ℝ) :
    HasDerivAt (fieldState hL Z.val Z.cont) (fieldState hL Z.dt Z.contT t) t := by
  let V := fieldProfile L Z.val Z.cont
  let D := fieldProfile L Z.dt Z.contT
  have hd : HasDerivAt V (D t) t := by
    apply Lift.profile_hasDerivAt V D t
    · exact Z.contT.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · intro s x
      exact Z.time s x ((uIcc_of_le hL).symm ▸ x.property)
  exact (profileToLp hL).hasFDerivAt.comp_hasDerivAt t hd

theorem preparedState_at_join {L : ℝ} (hL : 0 ≤ L) (ψ : SmoothInput L) (r : ℝ) :
    let Z := preparedField ψ r
    let P := fieldState hL Z.val Z.cont
    P (1/2) = testState (r • ψ) ∧
    HasDerivAt P (testState (initialJet (r • ψ) 1)) (1/2) := by
  let Z := preparedField ψ r
  have c0 : prepCut 0 = 1 := prepCut_plateau (by norm_num)
  have dc0 : deriv prepCut 0 = 0 := by
    have eq : prepCut =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/16)] with t ht
      apply prepCut_plateau
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using le_of_lt (show dist t (0:ℝ)<1/16 from ht)
    simpa using eq.deriv_eq
  have e0 (x : ℝ) : Z.val (1/2) x = (r • ψ) x := by
    change preparedJet ψ 0 r (1/2) x = _
    simp [preparedJet,prepPolynomial,timePoly,prepJet,initialJet,c0]
  have e1 (x : ℝ) : Z.dt (1/2) x = initialJet (r • ψ) 1 x := by
    change preparedDt ψ r (1/2) x = _
    simp [preparedDt,dc0,c0,prepPolynomial₁,timePoly₁,prepJet]
  have dval : fieldState hL Z.dt Z.contT (1/2) = testState (initialJet (r • ψ) 1) := by
    apply Lp.ext
    exact ((fieldState_ae hL _ _ _).trans (ae_of_all _ e1)).trans
      (smooth_memLp (initialJet (r • ψ) 1)).coeFn_toLp.symm
  constructor
  · apply Lp.ext
    exact ((fieldState_ae hL _ _ _).trans (ae_of_all _ e0)).trans (smooth_memLp (r • ψ)).coeFn_toLp.symm
  · exact dval ▸ fieldState_time_derivative hL Z (1/2)

theorem left_history_of_prefix {E : Type*} {A B : ℝ → E} {a : ℝ} (ha : 0 < a)
    (H : EqOn A B (Icc 0 a)) : A =ᶠ[𝓝[Iic a] a] B := by
  have hi : Ioi 0 ∈ 𝓝[Iic a] a := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  filter_upwards [self_mem_nhdsWithin,hi] with s hs hs'
  exact H ⟨le_of_lt hs',hs⟩

end KdV
