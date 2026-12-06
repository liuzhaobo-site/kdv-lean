module
public import KdV.Control.PreparedField
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KdV

theorem prepCut_flat {s : ℝ} (hs : |s| < 1/16) : prepCut s = 1 ∧ deriv prepCut s = 0 := by
  have H : prepCut =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt (g := fun _ => (1/16:ℝ)) continuousAt_const hs] with u hu
    exact prepCut_plateau hu.le
  exact ⟨H.self_of_nhds,by simpa using H.deriv_eq⟩

theorem prepCut_outside {s : ℝ} (hs : 1/8 < |s|) : prepCut s = 0 ∧ deriv prepCut s = 0 := by
  have H : prepCut =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hs] with u hu
    exact prepCut_off hu.le
  exact ⟨H.self_of_nhds,by simpa using H.deriv_eq⟩

theorem prepared_spatial_boundary {L : ℝ} (ψ : SmoothInput L) (r t : ℝ) :
    (preparedField ψ r).val t 0 = 0 ∧ (preparedField ψ r).val t L = 0 ∧
      (preparedField ψ r).dx t L = 0 := by
  have h (j n : ℕ) := test_iterate_boundary (prepJet ψ r j n) 0
  simp only [Function.iterate_zero_apply] at h
  simp [preparedField,preparedJet,prepPolynomial,timePoly,(h _ _).1,(h _ _).2.1]

theorem prepared_off {L : ℝ} (ψ : SmoothInput L) (r t x : ℝ) (ht : 1/8 < |t-1/2|) :
    (preparedField ψ r).val t x = 0 ∧ preparedBody ψ r t x = 0 := by
  obtain ⟨hz,hd⟩ := prepCut_outside ht
  simp only [preparedField,preparedBody,preparedJet,preparedDt,hz,hd,zero_mul,zero_add]
  exact ⟨trivial,trivial⟩

theorem prepared_join {L : ℝ} (ψ : SmoothInput L) (r x : ℝ) :
    (preparedField ψ r).val (1/2) x = (r • ψ) x ∧ (preparedField ψ r).dt (1/2) x = initialJet (r • ψ) 1 x := by
  obtain ⟨h,dh⟩ := prepCut_flat (s := 0) (by norm_num)
  simp [preparedField,preparedJet,preparedDt,prepPolynomial,prepPolynomial₁,timePoly,timePoly₁,
    prepJet,initialJet, h,dh]

theorem prepared_zero_amplitude {L : ℝ} (ψ : SmoothInput L) (t x : ℝ) :
    (preparedField ψ 0).val t x = 0 ∧ (preparedField ψ 0).dx t x = 0 ∧ preparedBody ψ 0 t x = 0 := by
  have hd0 : testDerivative (0 : SmoothInput L) = 0 := by ext z; change deriv (fun _ => (0:ℝ)) z = 0; simp
  have hj (j n : ℕ) : prepJet ψ 0 j n = 0 := by
    unfold prepJet
    rw [zero_smul,initialJet_zero_input]
    exact Function.iterate_fixed hd0 j
  simp [preparedField,preparedBody,preparedJet,preparedDt,prepPolynomial,prepPolynomial₁,timePoly,timePoly₁,hj]

theorem preparedBody_join_jets {L : ℝ} (ψ : SmoothInput L) (r x : ℝ) :
    let q := fun t => preparedBody ψ r t x
    q (1/2) = 0 ∧ deriv q (1/2) = 0 ∧ deriv (deriv q) (1/2) = 0 := by
  let v := fun n => initialJet (r • ψ) n x
  let a := fun n => testKdV (initialJet (r • ψ) n) x
  let b := fun n => testDerivative (initialJet (r • ψ) n) x
  let Q := fun t => prehistoryResidual v a b (t-1/2)
  let D := fun t => prehistoryResidual₁ v a b (t-1/2)
  let DD := fun t => prehistoryResidual₂ v a b (t-1/2)
  have Hd (t : ℝ) : HasDerivAt Q (D t) t ∧ HasDerivAt D (DD t) t := by
    obtain ⟨h₁,h₂⟩ := prehistory_residual_derivatives v a b (t-1/2)
    simpa [Q,D,DD,Function.comp_def] using And.intro
      (h₁.comp t ((hasDerivAt_id t).sub_const (1/2))) (h₂.comp t ((hasDerivAt_id t).sub_const (1/2)))
  have hm : Q (1/2) = 0 ∧ D (1/2) = 0 ∧ DD (1/2) = 0 := by
    simpa only [Q,D,DD,sub_self,v,a,b] using prehistory_residual_matching (r • ψ) x
  have he : (fun t => preparedBody ψ r t x) =ᶠ[𝓝 (1/2:ℝ)] Q := by
    have hn : ∀ᶠ t in 𝓝 (1/2:ℝ), |t-1/2| < 1/16 :=
      (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [hn] with t ht
    obtain ⟨hw,h'w⟩ := prepCut_flat ht
    simp only [Q,preparedBody,preparedDt,preparedJet,hw,h'w,zero_mul,one_mul,zero_add,
      prepPolynomial,prepPolynomial₁,prehistoryResidual,v,a,b]
    let c := fun n => prepJet ψ r 3 n x
    change timePoly₁ v _ + timePoly b _ + timePoly c _ + timePoly v _ * timePoly b _ =
      timePoly₁ v _ + timePoly a _ + timePoly v _ * timePoly b _
    have ha : a = fun n => b n + c n := by funext n; rfl
    have hadd (u : ℝ) : timePoly (fun n => b n + c n) u = timePoly b u + timePoly c u := by
      unfold timePoly; ring
    rw [ha,hadd,add_assoc (timePoly₁ ..)]
  have hD : deriv Q = D := funext fun t => (Hd t).1.deriv
  exact ⟨he.self_of_nhds.trans hm.1,he.deriv_eq.trans ((Hd _).1.deriv.trans hm.2.1),
    he.deriv.deriv_eq.trans (by rw [hD,(Hd _).2.deriv,hm.2.2])⟩

end KdV
