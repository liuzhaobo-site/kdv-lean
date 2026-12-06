module
public import KdV.Control.PrehistoryFamily
public import KdV.Moment.PaperDerivative
@[expose] public section
noncomputable section
open Set
open scoped ContDiff Topology
namespace KdV

def prepJet {L : ℝ} (ψ : SmoothInput L) (r : ℝ) (j n : ℕ) : SmoothInput L :=
  (testDerivative^[j]) (initialJet (r • ψ) n)

theorem prepJet_smooth {L : ℝ} (ψ : SmoothInput L) (j n : ℕ) :
    ContDiff ℝ ∞ (testFamily (fun r => prepJet ψ r j n)) := by
  induction j with
  | zero => exact initialJet_family_smooth ψ n
  | succ j ih =>
    simpa only [prepJet,Function.iterate_succ_apply'] using testFamily_derivative _ ih

def prepPolynomial {L : ℝ} (ψ : SmoothInput L) (j : ℕ) (r t x : ℝ) :=
  timePoly (fun n => prepJet ψ r j n x) (t-1/2)
def prepPolynomial₁ {L : ℝ} (ψ : SmoothInput L) (j : ℕ) (r t x : ℝ) :=
  timePoly₁ (fun n => prepJet ψ r j n x) (t-1/2)
def preparedJet {L : ℝ} (ψ : SmoothInput L) (j : ℕ) (r t x : ℝ) :=
  prepCut (t-1/2)*prepPolynomial ψ j r t x
def preparedDt {L : ℝ} (ψ : SmoothInput L) (r t x : ℝ) :=
  deriv prepCut (t-1/2)*prepPolynomial ψ 0 r t x + prepCut (t-1/2)*prepPolynomial₁ ψ 0 r t x

theorem prepared_smooth {L : ℝ} (ψ : SmoothInput L) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => preparedJet ψ j p.1.1 p.1.2 p.2) ∧
    ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => preparedDt ψ p.1.1 p.1.2 p.2) := by
  have hJ (i n : ℕ) : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => prepJet ψ p.1.1 i n p.2) :=
    (prepJet_smooth ψ i n).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hc : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => prepCut (p.1.2-1/2)) :=
    prepCut_smooth.comp ((contDiff_snd.comp contDiff_fst).sub contDiff_const)
  have hd : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => deriv prepCut (p.1.2-1/2)) :=
    (contDiff_infty_iff_deriv.mp prepCut_smooth).2.comp ((contDiff_snd.comp contDiff_fst).sub contDiff_const)
  constructor
  · unfold preparedJet prepPolynomial timePoly; fun_prop (disch := aesop)
  · unfold preparedDt prepPolynomial prepPolynomial₁ timePoly timePoly₁; fun_prop (disch := aesop)

theorem prepPolynomial_space {L : ℝ} (ψ : SmoothInput L) (j : ℕ) (r t x : ℝ) :
    HasDerivAt (prepPolynomial ψ j r t) (prepPolynomial ψ (j+1) r t x) x := by
  have h (n : ℕ) : HasDerivAt (prepJet ψ r j n) (prepJet ψ r (j+1) n x) x := by
    rw [show prepJet ψ r (j+1) n = testDerivative (prepJet ψ r j n) by
      simp only [prepJet,Function.iterate_succ_apply']]
    change HasDerivAt (prepJet ψ r j n) (deriv (prepJet ψ r j n) x) x
    exact ((prepJet ψ r j n).contDiff.differentiable (by simp) x).hasDerivAt
  exact (((h 0).add ((h 1).const_mul _)).add ((h 2).const_mul _)).add ((h 3).const_mul _)

theorem preparedJet_space {L : ℝ} (ψ : SmoothInput L) (j : ℕ) (r t x : ℝ) :
    HasDerivAt (preparedJet ψ j r t) (preparedJet ψ (j+1) r t x) x :=
  (prepPolynomial_space ψ j r t x).const_mul _

theorem prepared_time {L : ℝ} (ψ : SmoothInput L) (r t x : ℝ) :
    HasDerivAt (fun s => preparedJet ψ 0 r s x) (preparedDt ψ r t x) t := by
  let p := fun n => prepJet ψ r 0 n x
  have hc := ((prepCut_smooth.differentiable (by simp) (t-1/2)).hasDerivAt).comp t ((hasDerivAt_id t).sub_const (1/2))
  have h := (timePoly_derivatives p (t-1/2)).1.comp t ((hasDerivAt_id t).sub_const (1/2))
  simpa only [mul_one,Function.comp_def,id_eq,Pi.mul_def,preparedJet,preparedDt,prepPolynomial,prepPolynomial₁,p] using hc.mul h

def preparedField {L : ℝ} (ψ : SmoothInput L) (r : ℝ) : Moment.ClassicalField L where
  val := preparedJet ψ 0 r
  dt := preparedDt ψ r
  dx := preparedJet ψ 1 r
  dxx := preparedJet ψ 2 r
  dxxx := preparedJet ψ 3 r
  time t x _ := prepared_time ψ r t x
  space t x _ := ⟨preparedJet_space ψ 0 r t x,preparedJet_space ψ 1 r t x,preparedJet_space ψ 2 r t x⟩
  cont := (prepared_smooth ψ 0).1.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  contT := (prepared_smooth ψ 0).2.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  contX t := (prepared_smooth ψ 1).1.continuous.comp ((continuous_const (y := (r,t))).prodMk continuous_id)
  contXXX t := (prepared_smooth ψ 3).1.continuous.comp ((continuous_const (y := (r,t))).prodMk continuous_id)

def preparedBody {L : ℝ} (ψ : SmoothInput L) (r t x : ℝ) :=
  preparedDt ψ r t x + preparedJet ψ 1 r t x + preparedJet ψ 3 r t x +
    preparedJet ψ 0 r t x * preparedJet ψ 1 r t x

theorem preparedBody_smooth {L : ℝ} (ψ : SmoothInput L) :
    ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ => preparedBody ψ p.1.1 p.1.2 p.2) :=
  ((((prepared_smooth ψ 0).2.add (prepared_smooth ψ 1).1).add (prepared_smooth ψ 3).1)).add
    ((prepared_smooth ψ 0).1.mul (prepared_smooth ψ 1).1)

end KdV
