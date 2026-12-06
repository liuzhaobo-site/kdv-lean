module
public import KdV.Lift.CylinderExtension
public import KdV.Control.AdjointHigher
public import KdV.Paper.CylinderExistence
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace KdV
open Set

/-- The regularity of a single scalar PDE solution on the physical cylinder:
one time derivative and three spatial derivatives, continuous up to its edges. -/
structure CylinderRegularity (L T : ℝ) (u : SpaceTimeField) : Prop where
  time : ∀ x ∈ Icc 0 L, ContDiffOn ℝ 1 (fun t => u (t,x)) (Icc 0 T)
  space : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 3 (fun x => u (t,x)) (Icc 0 L)
  contT : ContinuousOn (fun p : ℝ×ℝ => dtField T u p.1 p.2) (Icc 0 T ×ˢ Icc 0 L)
  contX : ∀ n : ℕ, n ≤ 3 → ContinuousOn (fun p : ℝ×ℝ => dxField L n u p.1 p.2)
    (Icc 0 T ×ˢ Icc 0 L)

def InteriorKdV (L T : ℝ) (u : SpaceTimeField) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L,
    dtField T u t x + dxField L 1 u t x + dxField L 3 u t x + u (t,x)*dxField L 1 u t x = 0

theorem CylinderRegularity.closed_kdv {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u : SpaceTimeField} (hu : CylinderRegularity L T u) (h : InteriorKdV L T u) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      dtField T u t x + dxField L 1 u t x + dxField L 3 u t x + u (t,x)*dxField L 1 u t x = 0 := by
  let S := Icc 0 T ×ˢ Icc 0 L
  let O := Ioo 0 T ×ˢ Ioo 0 L
  have hcl : closure O = S := by
    dsimp only [O,S]
    rw [closure_prod_eq,closure_Ioo hT.ne,closure_Ioo hL.ne]
  have hsub : O ⊆ S := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have cu : ContinuousOn u S := by
    apply (hu.contX 0 (by decide)).congr
    intro p _
    simp only [dxField,iteratedDerivWithin_zero]
  have c := ((hu.contT.add (hu.contX 1 (by decide))).add (hu.contX 3 (by decide))).add
    (cu.mul (hu.contX 1 (by decide)))
  intro t ht x hx
  have hp : (t,x) ∈ S := ⟨ht,hx⟩
  exact ((c (t,x) hp).mono hsub).eq_const_of_mem_closure (hcl ▸ hp) (fun p hmem => h _ hmem.1 _ hmem.2)

noncomputable def CylinderRegularity.toSource {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u : SpaceTimeField} (hu : CylinderRegularity L T u)
    (hb : ∀ t ∈ Icc 0 T, u (t,0) = 0) (h : InteriorKdV L T u) : Lift.CylinderSource L T where
  y t x := u (t,x)
  yt := dtField T u
  y₁ := dxField L 1 u
  y₂ := dxField L 2 u
  y₃ := dxField L 3 u
  contY := by
    apply (hu.contX 0 (by decide)).congr
    intro p _
    simp only [dxField,iteratedDerivWithin_zero]
    rfl
  contT := hu.contT
  contX := hu.contX 1 (by decide)
  contXX := hu.contX 2 (by decide)
  time t ht x hx := ((hu.time x hx).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  space t ht x hx := by
    have hd := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hL)).mp
      (hu.space t ht)).2
    have d (n : ℕ) (hn : n < 3) : HasDerivWithinAt (dxField L n u t) (dxField L (n+1) u t x)
        (Icc 0 L) x := by
      change HasDerivWithinAt (iteratedDerivWithin n (fun s => u (t,s)) (Icc 0 L))
        (iteratedDerivWithin (n+1) (fun s => u (t,s)) (Icc 0 L) x) (Icc 0 L) x
      rw [iteratedDerivWithin_succ]
      exact (hd n hn x hx).hasDerivWithinAt
    refine ⟨?_,d 1 (by decide),d 2 (by decide)⟩
    apply (d 0 (by decide)).congr_of_mem _ hx
    intro s _
    simp only [dxField,iteratedDerivWithin_zero]
  left := hb
  kdv := hu.closed_kdv hL hT h

namespace Lift.CylinderSource

private theorem time_eq {L T : ℝ} (Y : CylinderSource L T) (hT : 0 < T)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    dtField T (Function.uncurry Y.y) t x = Y.yt t x :=
  (Y.time t ht x hx).derivWithin (uniqueDiffOn_Icc hT _ ht)

/-- The canonical derivative within the interval agrees with each specified jet. -/
theorem spatial_jets_eq {L T : ℝ} (Y : CylinderSource L T) (hL : 0 < L)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    EqOn (dxField L 1 (Function.uncurry Y.y) t) (Y.y₁ t) (Icc 0 L) ∧
    EqOn (dxField L 2 (Function.uncurry Y.y) t) (Y.y₂ t) (Icc 0 L) ∧
    EqOn (dxField L 3 (Function.uncurry Y.y) t) (Y.y₃ t) (Icc 0 L) := by
  have one : EqOn (dxField L 1 (Function.uncurry Y.y) t) (Y.y₁ t) (Icc 0 L) := by
    intro x hx
    simpa only [dxField,iteratedDerivWithin_one,Function.uncurry] using
      (Y.space t ht x hx).1.derivWithin (uniqueDiffOn_Icc hL _ hx)
  have two : EqOn (dxField L 2 (Function.uncurry Y.y) t) (Y.y₂ t) (Icc 0 L) := by
    intro x hx
    rw [show (2:ℕ) = 1+1 by decide,dxField,iteratedDerivWithin_succ]
    exact ((Y.space t ht x hx).2.1.congr_of_mem one hx).derivWithin (uniqueDiffOn_Icc hL _ hx)
  refine ⟨one,two,?_⟩
  intro x hx
  rw [show (3:ℕ) = 2+1 by decide,dxField,iteratedDerivWithin_succ]
  exact ((Y.space t ht x hx).2.2.congr_of_mem two hx).derivWithin (uniqueDiffOn_Icc hL _ hx)

theorem scalar_regularity {L T : ℝ} (Y : CylinderSource L T) (hL : 0 < L) (hT : 0 < T) :
    CylinderRegularity L T (Function.uncurry Y.y) := by
  let u := Function.uncurry Y.y
  let S := Icc 0 T ×ˢ Icc 0 L
  have ct : ContinuousOn (fun p : ℝ×ℝ => dtField T u p.1 p.2) S :=
    Y.contT.congr (fun _ hp => Y.time_eq hT hp.1 hp.2)
  have c3 : ContinuousOn (Function.uncurry Y.y₃) S := by
    apply (Y.contT.add Y.contX |>.add (Y.contY.mul Y.contX) |>.neg).congr
    intro p hp
    have e := Y.kdv _ hp.1 _ hp.2
    change Y.y₃ p.1 p.2 = -(Y.yt p.1 p.2 + Y.y₁ p.1 p.2 + Y.y p.1 p.2 * Y.y₁ p.1 p.2)
    linarith
  have cx (n : ℕ) (hn : n ≤ 3) : ContinuousOn (fun p : ℝ×ℝ => dxField L n u p.1 p.2) S := by
    interval_cases n
    · apply Y.contY.congr
      intro p _
      simp only [dxField,iteratedDerivWithin_zero,u]
    · exact Y.contX.congr fun _ hp => (Y.spatial_jets_eq hL hp.1).1 hp.2
    · exact Y.contXX.congr fun _ hp => (Y.spatial_jets_eq hL hp.1).2.1 hp.2
    · exact c3.congr fun _ hp => (Y.spatial_jets_eq hL hp.1).2.2 hp.2
  refine ⟨?_,?_,ct,cx⟩
  · intro x hx
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr ⟨?_,?_⟩
    · exact fun t ht => (Y.time t ht x hx).differentiableWithinAt
    · exact ct.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hx⟩)
  · intro t ht
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hL)).mpr
    refine ⟨fun n hn => (cx n hn).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht,hx⟩),?_⟩
    intro n hn x hx
    interval_cases n
    · simpa only [iteratedDerivWithin_zero,Function.uncurry] using (Y.space t ht x hx).1.differentiableWithinAt
    · exact ((Y.space t ht x hx).2.1.congr_of_mem (Y.spatial_jets_eq hL ht).1 hx).differentiableWithinAt
    · exact ((Y.space t ht x hx).2.2.congr_of_mem (Y.spatial_jets_eq hL ht).2.1 hx).differentiableWithinAt

theorem interior_kdv {L T : ℝ} (Y : CylinderSource L T) (hL : 0 < L) (hT : 0 < T) :
    InteriorKdV L T (Function.uncurry Y.y) := by
  intro t ht x hx
  have ht' := Ioo_subset_Icc_self ht
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨h1,_,h3⟩ := Y.spatial_jets_eq hL ht'
  rw [Y.time_eq hT ht' hx',h1 hx',h3 hx']
  exact Y.kdv t ht' x hx'

end Lift.CylinderSource

/-- Scalar form of the remaining small-data PDE existence theorem. It has no
auxiliary jet fields, and imposes the differential equation only in the interior. -/
def SmoothScalarExistence (L R : ℝ) : Prop :=
  ∀ T ∈ Ioc (0:ℝ) 1, ∀ (ψ : SmoothInput L) (g : SmoothInput T),
    ‖testState ψ‖ + ‖testState g‖ < R →
    ∃ u : SpaceTimeField, CylinderRegularity L T u ∧ InteriorKdV L T u ∧
      (∀ t ∈ Icc 0 T, u (t,0) = 0 ∧ u (t,L) = 0 ∧ dxField L 1 u t L = g t) ∧
      ∀ x ∈ Icc 0 L, u (0,x) = ψ x

theorem smoothCylinder_iff_scalar {L R : ℝ} (hL : 0 < L) :
    SmoothCylinderExistence L R ↔ SmoothScalarExistence L R := by
  constructor
  · intro h T ht ψ g hs
    obtain ⟨Y,hb,hi⟩ := h T ht ψ g hs
    refine ⟨Function.uncurry Y.y,Y.scalar_regularity hL ht.1,Y.interior_kdv hL ht.1,?_,hi⟩
    intro t hm
    exact ⟨Y.left t hm,(hb t hm).1,((Y.spatial_jets_eq hL hm).1 (right_mem_Icc.mpr hL.le)).trans (hb t hm).2⟩
  · intro h T ht ψ g hs
    obtain ⟨u,hu,hp,hb,hi⟩ := h T ht ψ g hs
    exact ⟨hu.toSource hL ht.1 (fun t hm => (hb t hm).1) hp,fun t hm => (hb t hm).2,hi⟩

end KdV
