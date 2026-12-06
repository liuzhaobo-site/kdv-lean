module
public import KdV.Control.SmoothLinearExtension
public import KdV.Control.ForcedParameter

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory
namespace KdV

def trajectoryProfile {L T : ℝ} (hL : 0 ≤ L) (v : ℝ → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v)) : OnSegment T (IntervalL2 L) :=
  ⟨fun t => fieldState hL v hv t,(fieldState_continuous hL _ hv).comp continuous_subtype_val⟩

theorem flatten_trajectoryProfile {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (v : ℝ → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    flattenProfile hT (trajectoryProfile hL v hv) t = fieldState hL v hv t := by
  unfold flattenProfile; rw [projIcc_of_mem hT ht]; rfl

def classicalEnergyPair {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx)) : EnergyPair L T :=
  (trajectoryProfile hL W.val W.cont,profileToLp hT (trajectoryProfile hL W.dx hX))

theorem classicalEnergyPair_grad {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx)) :
    ⇑(classicalEnergyPair hL hT W hX).2 =ᵐ[intervalMeasure T] fieldState hL W.dx hX := by
  filter_upwards [profileToLp_ae hT (trajectoryProfile hL W.dx hX),ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
  exact ht.trans (flatten_trajectoryProfile hL hT _ hX (Ioo_subset_Icc_self hm))

def classicalEnergyState {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx)) (bc : ∀ t ∈ Icc 0 T, W.val t 0 = 0 ∧ W.val t L = 0) :
    EnergyBanach hL.le hT := by
  refine ⟨classicalEnergyPair hL.le hT W hX, (energyPair_iff hL.le hT _).mpr ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,classicalEnergyPair_grad hL.le hT W hX] with t hm he
  have ht := Ioo_subset_Icc_self hm
  rw [he]
  change DirichletSlice L (flattenProfile hT (trajectoryProfile hL.le W.val W.cont) t) _
  rw [flatten_trajectoryProfile hL.le hT _ W.cont ht]
  exact forced_dirichlet_slice hL W hX (bc t ht).1 (bc t ht).2

theorem classicalEnergyState_val {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx)) (bc : ∀ t ∈ Icc 0 T, W.val t 0 = 0 ∧ W.val t L = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    flattenProfile hT (classicalEnergyState hL hT W hX bc).val.1 t = fieldState hL.le W.val W.cont t :=
  flatten_trajectoryProfile hL.le hT _ W.cont ht

/-- Interpret a smooth manufactured history in exactly the same forced
nonlinear equation as the rough solution, including the volume forcing. -/
theorem LinearNeumannResponse.classical_energy_mild {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (F : LinearNeumannResponse hL.le hT.le) (W : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry W.dx)) (bc : ∀ t ∈ Icc 0 T, W.val t 0 = 0 ∧ W.val t L = 0)
    (f : ℝ → ℝ → ℝ) (z : LinearInput L T)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, W.dt t x+W.dx t x+W.dxxx t x+W.val t x*W.dx t x=f t x)
    (hi : ⇑z.1.1 =ᵐ[intervalMeasure L] W.val 0)
    (hu : ⇑z.1.2 =ᵐ[intervalMeasure T] fun t => W.dx t L)
    (hq : ∀ᵐ t ∂intervalMeasure T, ⇑(z.2 t) =ᵐ[intervalMeasure L] f t) :
    let Y := classicalEnergyState hL hT.le W hX bc
    Y = F.linearInputCLM z + F.duhamel Y Y := by
  let Y := classicalEnergyState hL hT.le W hX bc
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ⇑(flattenProfile hT.le Y.val.1 t) =ᵐ[intervalMeasure L] W.val t := by
    rw [show flattenProfile hT.le Y.val.1 t = _ from classicalEnergyState_val hL hT.le W hX bc ht]
    exact fieldState_ae hL.le W.val W.cont t
  apply (F.forced_mild_iff z Y).mpr
  refine ⟨Lp.ext ((hv 0 ⟨le_rfl,hT.le⟩).trans hi.symm),?_⟩
  apply classical_forcedWeak hL hT W hX (fun t x => f t x-W.val t x*W.dx t x) (fun t ht x hx => eq_sub_of_add_eq (hpde t ht x hx)) bc _ _ _ _ hi hu _ hv
  let P := energyProductCLM hL.le hT.le Y Y
  filter_upwards [Lp.coeFn_sub z.2 P,energyProductCLM_ae hL.le hT.le Y Y,
    classicalEnergyPair_grad hL.le hT.le W hX,hq,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t he hp hg hq' htm
  change (z.2-P) t = z.2 t-P t at he
  rw [he]
  have hx' : ⇑(Y.val.2 t) =ᵐ[intervalMeasure L] W.dx t := by
    change Y.val.2 t = _ at hg
    rw [hg]; exact fieldState_ae hL.le W.dx hX t
  filter_upwards [Lp.coeFn_sub (z.2 t) (P t),hp,hq',hv t (Ioo_subset_Icc_self htm),hx'] with x hsub hprod hforce hval hder
  change P t x = _ at hprod
  rw [hsub,Pi.sub_apply,hforce,hprod,hval,hder]


theorem trajectoryProfile_family_cont {A : Type*} [TopologicalSpace A] {L T : ℝ} (hL : 0 ≤ L)
    (w : A → ℝ → ℝ → ℝ) (hw : ∀ a, Continuous (Function.uncurry (w a)))
    (hc : Continuous (fun p : (A × ℝ) × ℝ => w p.1.1 p.1.2 p.2)) :
    Continuous (fun a => trajectoryProfile (T := T) hL (w a) (hw a)) := by
  let U := fun p : A × Icc (0:ℝ) T => fieldProfile L (w p.1) (hw p.1) p.2
  have hproj : Continuous (fun p : (A × Icc (0:ℝ) T) × Icc (0:ℝ) L =>
      ((p.1.1,(p.1.2:ℝ)),(p.2:ℝ))) :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hU : Continuous U := ContinuousMap.continuous_of_continuous_uncurry _ (hc.comp hproj)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (profileToLp hL).continuous.comp (f := U) hU

/-- On a fixed compact cylinder joint continuity in an amplitude parameter
controls the actual Banach energy norm of the manufactured histories. -/
theorem classicalEnergyPair_family_cont {A : Type*} [TopologicalSpace A] {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (W : A → Moment.ClassicalField L) (hX : ∀ a, Continuous (Function.uncurry (W a).dx))
    (hv : Continuous (fun p : (A × ℝ) × ℝ => (W p.1.1).val p.1.2 p.2))
    (hg : Continuous (fun p : (A × ℝ) × ℝ => (W p.1.1).dx p.1.2 p.2)) :
    Continuous (fun a => classicalEnergyPair hL hT (W a) (hX a)) := by
  have c₁ := trajectoryProfile_family_cont (T := T) hL (fun a => (W a).val) (fun a => (W a).cont) hv
  have c₂ := trajectoryProfile_family_cont (T := T) hL (fun a => (W a).dx) hX hg
  exact c₁.prodMk ((profileToLp hT).continuous.comp c₂)

end KdV
