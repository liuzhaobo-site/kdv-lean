module

public import KdV.Control.SpaceTimeProduct
public import KdV.Control.QuadraticFlow

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

open MeasureTheory Set
namespace KdV

abbrev KdVForcing (L T : ℝ) := Lp (IntervalL2 L) 1 (intervalMeasure T)
abbrev NeumannData (L T : ℝ) := IntervalL2 L × IntervalL2 T

/-- Weak form of yₜ+Dy=q with the paper's right Neumann input. -/
def ForcedWeak (L T : ℝ) (d : NeumannData L T) (q : KdVForcing L T)
    (y : ℝ → IntervalL2 L) : Prop :=
  ∀ φ, AdjointTest L T φ →
    (∫ x, d.1 x * φ (0,x) ∂intervalMeasure L) +
    (∫ t, d.2 t * dxField L 1 φ t L ∂intervalMeasure T) +
    (∫ t, ∫ x, y t x * (dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x) +
          q t x * φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) = 0

/-- A bounded *linear* Neumann response, with existence and uniqueness stated
against the weak equation. Its construction is the remaining linear PDE input. -/
structure LinearNeumannResponse {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) where
  data : NeumannData L T →L[ℝ] EnergyBanach hL hT
  source : KdVForcing L T →L[ℝ] EnergyBanach hL hT
  represents : ∀ (d : NeumannData L T) (q : KdVForcing L T) (Y : EnergyBanach hL hT),
    Y = data d + source q ↔ flattenProfile hT Y.val.1 0 = d.1 ∧
      ForcedWeak L T d q (flattenProfile hT Y.val.1)

theorem forcedWeak_neg_product {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (d : NeumannData L T)
    (Y : EnergyBanach hL hT) :
    ForcedWeak L T d (-(energyProductCLM hL hT Y Y)) (flattenProfile hT Y.val.1) ↔
      WeakIdentity L T d.1 d.2 (flattenProfile hT Y.val.1) Y.val.2 := by
  let p := energyProductCLM hL hT Y Y
  have hs : ∀ᵐ t ∂intervalMeasure T, ⇑((-p) t) =ᵐ[intervalMeasure L]
      fun x => -(flattenProfile hT Y.val.1 t x*Y.val.2 t x) := by
    filter_upwards [Lp.coeFn_neg p,energyProductCLM_ae hL hT Y Y] with t ht hy
    change (-p) t = -(p t) at ht
    rw [ht]
    filter_upwards [Lp.coeFn_neg (p t),hy] with x hx hz
    rw [hx]; exact congrArg Neg.neg hz
  have eq (φ : SpaceTimeField) :
      (∫ t, ∫ x, flattenProfile hT Y.val.1 t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
        + (-p) t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) =
      (∫ t, ∫ x, flattenProfile hT Y.val.1 t x*(dtField T φ t x+dxField L 1 φ t x+dxField L 3 φ t x)
        - flattenProfile hT Y.val.1 t x*Y.val.2 t x*φ (t,x) ∂intervalMeasure L ∂intervalMeasure T) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hs] with t ht
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]; ring
  constructor <;> intro h φ hφ
  · rw [← eq φ]; exact h φ hφ
  · rw [eq φ]; exact h φ hφ

namespace LinearNeumannResponse

variable {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (F : LinearNeumannResponse hL hT)

/-- Negative Duhamel term for the source `-y*yₓ`. -/
def duhamel : EnergyBanach hL hT →L[ℝ] EnergyBanach hL hT →L[ℝ] EnergyBanach hL hT :=
  ((-F.source).postcomp (EnergyBanach hL hT)).comp (energyProductCLM hL hT)

theorem duhamel_apply (u v : EnergyBanach hL hT) :
    F.duhamel u v = F.source (-(energyProductCLM hL hT u v)) := by
  rw [map_neg]; rfl

theorem duhamel_norm : ‖F.duhamel‖ ≤ ‖F.source‖*Real.sqrt L := by
  apply F.duhamel.opNorm_le_bound₂ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  intro f g
  rw [F.duhamel_apply,map_neg,norm_neg]
  calc
    _ ≤ ‖F.source‖*‖energyProductCLM hL hT f g‖ := F.source.le_opNorm _
    _ ≤ ‖F.source‖*(Real.sqrt L*‖f‖*‖g‖) :=
      mul_le_mul_of_nonneg_left (energyProductCLM_bound hL hT f g) (norm_nonneg _)
    _ = _ := by ring

theorem mild_iff (d : NeumannData L T) (Y : EnergyBanach hL hT) :
    Y = F.data d + F.duhamel Y Y ↔ flattenProfile hT Y.val.1 0 = d.1 ∧
      WeakIdentity L T d.1 d.2 (flattenProfile hT Y.val.1) Y.val.2 := by
  rw [F.duhamel_apply,F.represents,forcedWeak_neg_product]

theorem energy_of_mild {d : NeumannData L T} {Y : EnergyBanach hL hT}
    (hY : Y = F.data d + F.duhamel Y Y) :
    EnergySolution L T d.1 d.2 (flattenProfile hT Y.val.1) := by
  obtain ⟨hin,hweak⟩ := (F.mild_iff d Y).mp hY
  exact ⟨(Y.val.1.continuous.comp continuous_projIcc).continuousOn,hin,
    profile_memLp hT _,Y.val.2,Lp.memLp _,(energyPair_iff hL hT Y.val).mp Y.property,hweak⟩

theorem small_lipschitz {R : ℝ} (hs : ‖F.source‖*Real.sqrt L*R ≤ 1/4)
    {d e : NeumannData L T} {Y Z : EnergyBanach hL hT}
    (hy : Y = F.data d + F.duhamel Y Y) (hz : Z = F.data e + F.duhamel Z Z)
    (hyR : ‖Y‖ ≤ R) (hzR : ‖Z‖ ≤ R) :
    ‖Y-Z‖ ≤ 2*‖F.data‖*‖d-e‖ := by
  have h₁ := mul_le_mul_of_nonneg_right F.duhamel_norm (le_trans (norm_nonneg _) hyR)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hyR hzR) (norm_nonneg F.duhamel)
  have hsmall : ‖F.duhamel‖*(‖Y‖+‖Z‖) ≤ 1/2 := by linarith
  have H := stable_quadratic_solution F.duhamel hy hz hsmall
  rw [← map_sub] at H
  linarith only [H,F.data.le_opNorm (d-e)]

/-- Every solution in the chosen closed ball for the same data is equal to Y. -/
theorem small_unique {R : ℝ} (hs : ‖F.source‖*Real.sqrt L*R ≤ 1/4)
    {d : NeumannData L T} {Y Z : EnergyBanach hL hT}
    (hy : Y = F.data d + F.duhamel Y Y) (hz : Z = F.data d + F.duhamel Z Z)
    (hyR : ‖Y‖ ≤ R) (hzR : ‖Z‖ ≤ R) : Y = Z := by
  have H := F.small_lipschitz hs hy hz hyR hzR
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [sub_self,norm_zero,mul_zero] using H

def solutionRadius := 1/(4*(‖F.source‖*Real.sqrt L+1))
def dataRadius := F.solutionRadius/(2*(‖F.data‖+1))

theorem solutionRadius_pos : 0 < F.solutionRadius := by unfold solutionRadius; positivity
theorem dataRadius_pos : 0 < F.dataRadius := div_pos F.solutionRadius_pos (by positivity)

theorem radius_contracts : ‖F.source‖*Real.sqrt L*F.solutionRadius ≤ 1/4 := by
  let k := ‖F.source‖*Real.sqrt L
  have hk : 0 ≤ k := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  change k*(1/(4*(k+1))) ≤ 1/4
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  field_simp
  linarith

set_option maxHeartbeats 800000 in
theorem exists_small_solution (d : NeumannData L T) (hd : ‖d‖ ≤ F.dataRadius) :
    ∃ Y : EnergyBanach hL hT, ‖Y‖ ≤ F.solutionRadius ∧
      Y = F.data d + F.duhamel Y Y ∧ EnergySolution L T d.1 d.2 (flattenProfile hT Y.val.1) ∧
      ‖Y‖ ≤ 2*‖F.data‖*‖d‖ := by
  have hd' := (le_div_iff₀ (by positivity : 0 < 2*(‖F.data‖+1))).mp hd
  have hd'' : ‖F.data d‖ ≤ F.solutionRadius/2 := by linarith [F.data.le_opNorm d,norm_nonneg d]
  have hs : ‖F.duhamel‖*F.solutionRadius ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right F.duhamel_norm F.solutionRadius_pos.le).trans F.radius_contracts
  obtain ⟨Y,hyR,hy⟩ := exists_quadratic_solution F.duhamel (F.data d) F.solutionRadius_pos.le hd'' hs
  refine ⟨Y,hyR,hy.symm,F.energy_of_mild hy.symm,?_⟩
  have hz : (0 : EnergyBanach hL hT) = F.data 0 + F.duhamel 0 0 := by
    rw [F.data.map_zero,F.duhamel.map_zero,ContinuousLinearMap.zero_apply,add_zero]
  simpa only [sub_zero] using F.small_lipschitz F.radius_contracts hy.symm hz hyR (by simpa only [norm_zero] using F.solutionRadius_pos.le)

end LinearNeumannResponse
end KdV
