module
public import KdV.Control.ForcingDensity
public import KdV.Control.ClassicalForcedWeak

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set
namespace KdV

/-- A classical forced trajectory and the exact functions represented by all
four Banach components of its data and energy state. -/
structure ClassicalNeumannRep {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (d : LinearInput L T) (a : EnergyBanach hL hT) where
  Y : Moment.ClassicalField L
  f : ℝ → ℝ → ℝ
  contF : Continuous (Function.uncurry f)
  contX : Continuous (Function.uncurry Y.dx)
  pde : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x
  boundary : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0
  initial : ⇑d.1.1 =ᵐ[intervalMeasure L] Y.val 0
  control : ⇑d.1.2 =ᵐ[intervalMeasure T] fun t => Y.dx t L
  source : ∀ᵐ t ∂intervalMeasure T, ⇑(d.2 t) =ᵐ[intervalMeasure L] f t
  value : ∀ t : Icc (0:ℝ) T, ⇑(a.val.1 t) =ᵐ[intervalMeasure L] Y.val t
  gradient : ∀ᵐ t ∂intervalMeasure T, ⇑(a.val.2 t) =ᵐ[intervalMeasure L] Y.dx t

namespace ClassicalNeumannRep
variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
variable {d e : LinearInput L T} {a b : EnergyBanach hL hT}

theorem weak {hL' : 0 < L} {hT' : 0 < T} (r : ClassicalNeumannRep hL'.le hT'.le d a) :
    flattenProfile hT'.le a.val.1 0 = d.1.1 ∧ ForcedWeak L T d.1 d.2 (flattenProfile hT'.le a.val.1) := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) :
      ⇑(flattenProfile hT'.le a.val.1 t) =ᵐ[intervalMeasure L] r.Y.val t := by
    unfold flattenProfile; rw [projIcc_of_mem hT'.le ht]; exact r.value ⟨t,ht⟩
  exact ⟨Lp.ext ((hv 0 ⟨le_rfl,hT'.le⟩).trans r.initial.symm), classical_forcedWeak hL' hT' r.Y
    r.contX r.f r.pde r.boundary d.1.1 d.1.2 d.2 _ r.initial r.control r.source hv⟩

theorem bound (r : ClassicalNeumannRep hL hT d a) (hT₁ : T ≤ 1) :
    ‖a‖ ≤ (3*(2+Real.sqrt ((16+6*L)/3)))*‖d‖ :=
  classicalLinearSolver_bound hL hT hT₁ d a r.Y r.f r.contF r.contX r.pde r.boundary
    r.initial r.control r.source r.value r.gradient

/-- Addition of two classical realizations preserves the derivatives, traces
and almost-everywhere representatives of the Banach data. -/
def add (r : ClassicalNeumannRep hL hT d a) (s : ClassicalNeumannRep hL hT e b) :
    ClassicalNeumannRep hL hT (d+e) (a+b) where
  Y := {
    val := fun t x => r.Y.val t x + s.Y.val t x
    dt := fun t x => r.Y.dt t x + s.Y.dt t x
    dx := fun t x => r.Y.dx t x + s.Y.dx t x
    dxx := fun t x => r.Y.dxx t x + s.Y.dxx t x
    dxxx := fun t x => r.Y.dxxx t x + s.Y.dxxx t x
    time := fun t x hx => (r.Y.time t x hx).add (s.Y.time t x hx)
    space := fun t x hx => ⟨((r.Y.space t x hx).1).add ((s.Y.space t x hx).1),
      ((r.Y.space t x hx).2.1).add ((s.Y.space t x hx).2.1),
      ((r.Y.space t x hx).2.2).add ((s.Y.space t x hx).2.2)⟩
    cont := r.Y.cont.add s.Y.cont
    contT := r.Y.contT.add s.Y.contT
    contX := fun t => (r.Y.contX t).add (s.Y.contX t)
    contXXX := fun t => (r.Y.contXXX t).add (s.Y.contXXX t) }
  f := fun t x => r.f t x + s.f t x
  contF := r.contF.add s.contF
  contX := r.contX.add s.contX
  pde := by intro t ht x hx; dsimp; linarith only [r.pde t ht x hx, s.pde t ht x hx]
  boundary := by
    intro t ht; simp only [(r.boundary t ht).1,(s.boundary t ht).1,(r.boundary t ht).2,
      (s.boundary t ht).2,add_zero,and_self]
  initial := (Lp.coeFn_add d.1.1 e.1.1).trans (r.initial.add s.initial)
  control := (Lp.coeFn_add d.1.2 e.1.2).trans (r.control.add s.control)
  source := by
    filter_upwards [Lp.coeFn_add d.2 e.2,r.source,s.source] with t he hr hs
    change ⇑((d.2+e.2) t) =ᵐ[intervalMeasure L] _
    rw [he]
    exact (Lp.coeFn_add (d.2 t) (e.2 t)).trans (hr.add hs)
  value := fun t => (Lp.coeFn_add (a.val.1 t) (b.val.1 t)).trans ((r.value t).add (s.value t))
  gradient := by
    filter_upwards [Lp.coeFn_add a.val.2 b.val.2,r.gradient,s.gradient] with t he hr hs
    change ⇑((a.val.2+b.val.2) t) =ᵐ[intervalMeasure L] _
    rw [he]
    exact (Lp.coeFn_add (a.val.2 t) (b.val.2 t)).trans (hr.add hs)

def smul (c : ℝ) (r : ClassicalNeumannRep hL hT d a) :
    ClassicalNeumannRep hL hT (c • d) (c • a) where
  Y := {
    val := fun t x => c * r.Y.val t x
    dt := fun t x => c * r.Y.dt t x
    dx := fun t x => c * r.Y.dx t x
    dxx := fun t x => c * r.Y.dxx t x
    dxxx := fun t x => c * r.Y.dxxx t x
    time := fun t x hx => (r.Y.time t x hx).const_mul c
    space := fun t x hx => ⟨((r.Y.space t x hx).1).const_mul c,
      ((r.Y.space t x hx).2.1).const_mul c,((r.Y.space t x hx).2.2).const_mul c⟩
    cont := continuous_const.mul r.Y.cont
    contT := continuous_const.mul r.Y.contT
    contX := fun t => continuous_const.mul (r.Y.contX t)
    contXXX := fun t => continuous_const.mul (r.Y.contXXX t) }
  f := fun t x => c * r.f t x
  contF := continuous_const.mul r.contF
  contX := continuous_const.mul r.contX
  pde := by intro t ht x hx; dsimp; rw [← mul_add,← mul_add,r.pde t ht x hx]
  boundary := by intro t ht; simp only [(r.boundary t ht).1,(r.boundary t ht).2,mul_zero,and_self]
  initial := (Lp.coeFn_smul c d.1.1).trans (r.initial.const_smul c)
  control := (Lp.coeFn_smul c d.1.2).trans (r.control.const_smul c)
  source := by
    filter_upwards [Lp.coeFn_smul c d.2,r.source] with t he hr
    change ⇑((c • d.2) t) =ᵐ[intervalMeasure L] _
    rw [he]
    exact (Lp.coeFn_smul c (d.2 t)).trans (hr.const_smul c)
  value := fun t => (Lp.coeFn_smul c (a.val.1 t)).trans ((r.value t).const_smul c)
  gradient := by
    filter_upwards [Lp.coeFn_smul c a.val.2,r.gradient] with t he hr
    change ⇑((c • a.val.2) t) =ᵐ[intervalMeasure L] _
    rw [he]
    exact (Lp.coeFn_smul c (a.val.2 t)).trans (hr.const_smul c)

theorem unique (hT₁ : T ≤ 1) (r : ClassicalNeumannRep hL hT d a) (s : ClassicalNeumannRep hL hT d b) :
    a = b := by
  have h := (r.add (s.smul (-1))).bound hT₁
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using h

end ClassicalNeumannRep


/-- The Dirichlet boundary values and the classical spatial derivative give the
primitive constraint that defines the energy space. -/
theorem forced_dirichlet_slice {L : ℝ} (hL : 0 < L) (Y : Moment.ClassicalField L)
    (hX : Continuous (Function.uncurry Y.dx)) {t : ℝ} (left : Y.val t 0 = 0) (right : Y.val t L = 0) :
    DirichletSlice L (fieldState hL.le Y.val Y.cont t) (fieldState hL.le Y.dx hX t) := by
  let g := fieldState hL.le Y.dx hX t
  have hg := fieldState_ae hL.le _ hX t
  have hcx : Continuous (Y.dx t) := hX.comp (continuous_const.prodMk continuous_id)
  have eqInt (x) (hx : x ∈ Icc 0 L) : (∫ s in (0:ℝ)..x, g s) = Y.val t x := by
    have hi : ⇑g =ᵐ[volume.restrict (Ioo 0 x)] Y.dx t :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl) hg
    calc
      (∫ s in (0:ℝ)..x, g s) = ∫ s in (0:ℝ)..x, Y.dx t s := by
        rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1,
          integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae hi
      _ = Y.val t x - Y.val t 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (Y.space t s (uIcc_of_le hL.le ▸ Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ hs))).1)
        (hcx.intervalIntegrable 0 x)
      _ = _ := by rw [left,sub_zero]
  constructor
  · filter_upwards [fieldState_ae hL.le _ Y.cont t,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x ex hi
    exact ex.trans (eqInt x (Ioo_subset_Icc_self hi)).symm
  · exact (eqInt L ⟨hL.le,le_rfl⟩).trans right


/-- Form the closed energy-space element represented by the genuine classical
solution and its gradient using only the two Dirichlet boundary values. -/
theorem classicalNeumannRep_of_field {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (d : LinearInput L T) (Y : Moment.ClassicalField L) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0)
    (hi : ⇑d.1.1 =ᵐ[intervalMeasure L] Y.val 0)
    (hb : ⇑d.1.2 =ᵐ[intervalMeasure T] fun t => Y.dx t L)
    (hq : ∀ᵐ t ∂intervalMeasure T, ⇑(d.2 t) =ᵐ[intervalMeasure L] f t) :
    ∃ a, Nonempty (ClassicalNeumannRep hL.le hT d a) := by
  let u : OnSegment T (IntervalL2 L) := ⟨fun t => fieldState hL.le Y.val Y.cont t,
    (fieldState_continuous hL.le _ Y.cont).comp continuous_subtype_val⟩
  let hg := segment_memLp (T := T) 2 (fieldState_continuous hL.le Y.dx hx)
  let v : MixedL2 T L := hg.toLp
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) :
      flattenProfile hT u t = fieldState hL.le Y.val Y.cont t := by
    simp only [flattenProfile,projIcc_of_mem hT ht]; rfl
  have hv : ⇑v =ᵐ[intervalMeasure T] fieldState hL.le Y.dx hx := hg.coeFn_toLp
  have hk : (u,v) ∈ (energyConstraints hL.le hT).ker := by
    apply (energyPair_iff hL.le hT (u,v)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hv] with t ht' he
    have ht := Ioo_subset_Icc_self ht'
    simpa only [hu t ht,he] using forced_dirichlet_slice hL Y hx (bc t ht).1 (bc t ht).2
  refine ⟨⟨(u,v),hk⟩,⟨⟨Y,f,hf,hx,eqn,bc,hi,hb,hq,fun t => fieldState_ae hL.le _ Y.cont t,?_⟩⟩⟩
  filter_upwards [hv] with t ht
  change ⇑(v t) =ᵐ[intervalMeasure L] Y.dx t
  rw [ht]; exact fieldState_ae hL.le _ hx t

abbrev compatibleData (L T : ℝ) := ((smoothSubspace L).prod (smoothSubspace T)).prod (smoothForcings L T)

/-- Existence of a classical solution for each compatible input suffices to
construct the linear solver. No linearity or prior bound on a solution map is assumed. -/
theorem boundedSolverOfCompatibleExistence {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hT₁ : T ≤ 1)
    (classicalExist : ∀ s : compatibleData L T, ∃ a, Nonempty (ClassicalNeumannRep hL.le hT.le s.val a)) :
    ∃ F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
      ‖F‖ ≤ 3*(2+Real.sqrt ((16+6*L)/3)) ∧ ∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
        ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1) := by
  classical
  choose w hw using classicalExist
  let r := fun s => Classical.choice (hw s)
  let A : compatibleData L T →ₗ[ℝ] EnergyBanach hL.le hT.le :=
    { toFun := w
      map_add' := fun s t => (r (s+t)).unique hT₁ ((r s).add (r t))
      map_smul' := fun c s => (r (c • s)).unique hT₁ ((r s).smul c) }
  obtain ⟨F,hB,_,hweak,_⟩ := extendLinearNeumann hL hT (compatibleData L T) (compatibleInput_dense L T)
    A (by positivity) (fun s => (r s).bound hT₁) (fun s => (r s).weak (hL' := hL) (hT' := hT))
  exact ⟨F,hB,hweak⟩

end KdV
