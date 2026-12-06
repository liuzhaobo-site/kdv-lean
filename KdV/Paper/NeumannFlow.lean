module

public import KdV.Control.NeumannCausality
public import KdV.Paper.Reduction

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 700000

open Set
namespace KdV

/-- The remaining linear hypotheses, with both operator bounds uniform on 0<T≤1. -/
structure UniformLinearNeumann {L : ℝ} (hL : 0 ≤ L) where
  response : (T : ℝ) → (hT : T ∈ Ioc 0 1) → LinearNeumannResponse hL hT.1.le
  dataBound : ℝ
  sourceBound : ℝ
  data_nonneg : 0 ≤ dataBound
  source_nonneg : 0 ≤ sourceBound
  data_le : ∀ T hT, ‖(response T hT).data‖ ≤ dataBound
  source_le : ∀ T hT, ‖(response T hT).source‖ ≤ sourceBound
  causal : ∀ T hT, (response T hT).Causal

namespace UniformLinearNeumann

variable {L : ℝ} {hL : 0 ≤ L} (F : UniformLinearNeumann hL)

def radius := (1/(4*(F.sourceBound*Real.sqrt L+1)))/(2*(F.dataBound+1))

theorem radius_pos : 0 < F.radius := by
  have hs := F.source_nonneg; have hd := F.data_nonneg
  unfold radius; positivity

theorem radius_le (T : ℝ) (hT : T ∈ Ioc 0 1) : F.radius ≤ (F.response T hT).dataRadius := by
  unfold radius LinearNeumannResponse.dataRadius LinearNeumannResponse.solutionRadius
  have hs := F.source_nonneg
  gcongr
  · exact F.source_le T hT
  · exact F.data_le T hT

def choice {T : ℝ} (hT : T ∈ Ioc 0 1) (d : NeumannData L T) : EnergyBanach hL hT.1.le :=
  if hd : ‖d‖ ≤ (F.response T hT).dataRadius
  then Classical.choose ((F.response T hT).exists_small_solution d hd) else 0

theorem admissible {T : ℝ} (hT : T ∈ Ioc 0 1) {x : IntervalL2 L} {u : IntervalL2 T}
    (h : ‖x‖+‖u‖ < F.radius) : ‖(x,u)‖ ≤ (F.response T hT).dataRadius := by
  have hmax : ‖(x,u)‖ ≤ ‖x‖+‖u‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg u)) (le_add_of_nonneg_left (norm_nonneg x))
  exact hmax.trans (h.le.trans (F.radius_le T hT))

theorem choice_spec {T : ℝ} (hT : T ∈ Ioc 0 1) (d : NeumannData L T)
    (hd : ‖d‖ ≤ (F.response T hT).dataRadius) :
    ‖F.choice hT d‖ ≤ (F.response T hT).solutionRadius ∧
    F.choice hT d = (F.response T hT).data d + (F.response T hT).duhamel (F.choice hT d) (F.choice hT d) ∧
    EnergySolution L T d.1 d.2 (flattenProfile hT.1.le (F.choice hT d).val.1) ∧
    ‖F.choice hT d‖ ≤ 2*‖(F.response T hT).data‖*‖d‖ := by
  unfold choice
  rw [dif_pos hd]
  exact Classical.choose_spec ((F.response T hT).exists_small_solution d hd)

def trajectory (T : ℝ) (x : IntervalL2 L) (u : IntervalL2 T) : ℝ → IntervalL2 L :=
  if hT : T ∈ Ioc 0 1 then flattenProfile hT.1.le (F.choice hT (x,u)).val.1 else 0

theorem trajectory_on {T : ℝ} (hT : T ∈ Ioc 0 1) (x : IntervalL2 L) (u : IntervalL2 T) :
    F.trajectory T x u = flattenProfile hT.1.le (F.choice hT (x,u)).val.1 :=
  dif_pos hT

theorem eval_le {L' T : ℝ} {h : 0 ≤ L'} {s : 0 ≤ T} (f : EnergyBanach h s) (t : ℝ) :
    ‖flattenProfile s f.val.1 t‖ ≤ ‖f‖ :=
  (f.val.1.norm_coe_le_norm (projIcc 0 T s t)).trans (le_max_left ..)

/-- A uniform nonlinear energy flow, including uniqueness among *all* weak energy solutions,
obtained using only bounded linear responses and their causality. -/
def toSmallEnergyFlow : SmallEnergyFlow L where
  radius := F.radius
  radius_pos := F.radius_pos
  K := 2*F.dataBound
  K_nonneg := mul_nonneg (by norm_num) F.data_nonneg
  solve := F.trajectory
  solves := by
    intro T hT x u hu
    rw [F.trajectory_on hT]
    exact (F.choice_spec hT (x,u) (F.admissible hT hu)).2.2.1
  unique := by
    intro T hT x u hu y hy
    rw [F.trajectory_on hT]
    have h := F.admissible hT hu
    exact (F.response T hT).unique_energy_solution (F.causal T hT) h hy (F.choice_spec hT (x,u) h).2.2.1
  bounded := by
    intro T hT x u hu t _
    rw [F.trajectory_on hT]
    have h := (F.choice_spec hT (x,u) (F.admissible hT hu)).2.2.2
    apply (eval_le _ _).trans (h.trans ?_)
    have hd : ‖(x,u)‖ ≤ ‖x‖+‖u‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg u)) (le_add_of_nonneg_left (norm_nonneg x))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (F.data_le T hT) (by norm_num)) hd
      (norm_nonneg _) (mul_nonneg (by norm_num) F.data_nonneg)
  continuous_terminal := by
    intro T hT x
    apply LipschitzOnWith.continuousOn (K := ⟨2*F.dataBound,mul_nonneg (by norm_num) F.data_nonneg⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hu' := F.choice_spec hT (x,u) (F.admissible hT hu)
    have hv' := F.choice_spec hT (x,v) (F.admissible hT hv)
    have hp := (F.response T hT).small_lipschitz (F.response T hT).radius_contracts hu'.2.1 hv'.2.1 hu'.1 hv'.1
    rw [F.trajectory_on hT,F.trajectory_on hT,dist_eq_norm,dist_eq_norm]
    let Y := F.choice hT (x,u)
    let Z := F.choice hT (x,v)
    change ‖flattenProfile hT.1.le Y.val.1 T - flattenProfile hT.1.le Z.val.1 T‖ ≤
      (2*F.dataBound)*‖u-v‖
    have he := eval_le (Y-Z) T
    change ‖flattenProfile hT.1.le Y.val.1 T-flattenProfile hT.1.le Z.val.1 T‖ ≤ ‖Y-Z‖ at he
    have hpair : ‖((x,u)-(x,v) : NeumannData L T)‖ = ‖u-v‖ := by
      change max ‖x-x‖ ‖u-v‖ = _
      simp only [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    rw [hpair] at hp
    exact he.trans (hp.trans (by gcongr; exact F.data_le T hT))

end UniformLinearNeumann
end KdV
