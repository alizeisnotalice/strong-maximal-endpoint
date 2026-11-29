import StrongMaximal.ChangedActionTiltGaussianJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace StrongMaximalEndpoint
open Complex Set
open scoped ENNReal ContDiff

@[local fun_prop] theorem R41_ofReal_contDiff {n : ℕ∞ω} :
    ContDiff ℝ n (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff

theorem R41_tiltedActionP_contDiff (a : ℝ) : ContDiff ℝ ⊤ (tiltedActionP a) := by
  have h (θ : ℝ) : 1+actionP a*(Real.exp (a*θ)-1) ≠ 0 := by
    have h1 := (R36_bernoulliNormalizer_pos a θ).ne'
    convert h1 using 1
    unfold R36_bernoulliNormalizer
    ring
  unfold tiltedActionP
  exact (show ContDiff ℝ ⊤ (fun θ : ℝ => actionP a*Real.exp (a*θ)) by fun_prop).div
    (show ContDiff ℝ ⊤ (fun θ : ℝ => 1+actionP a*(Real.exp (a*θ)-1)) by fun_prop) h

def R41_tiltFrequencyDomain : Set (ℝ×ℝ) := {v | v.1<1}

theorem R41_tiltFrequencyDomain_open : IsOpen R41_tiltFrequencyDomain :=
  isOpen_Iio.preimage continuous_fst

theorem R41_tiltFrequency_base_smooth (a : ℝ) (v : ℝ×ℝ) (hv : v ∈ R41_tiltFrequencyDomain) :
    ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => tiltedActionP a x.1) v ∧
    ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => (1-x.1)⁻¹) v ∧
    ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => saddleMean a x.1) v ∧
    ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => tiltedVariance a x.1) v := by
  have hp : ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => tiltedActionP a x.1) v :=
    ((R41_tiltedActionP_contDiff a).comp contDiff_fst).contDiffAt
  have hb : ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => (1-x.1)⁻¹) v :=
    (show ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => 1-x.1) v by fun_prop).inv
      (sub_pos.mpr (show v.1<1 from hv)).ne'
  refine ⟨hp,hb,?_,?_⟩
  · unfold saddleMean
    fun_prop
  · unfold tiltedVariance
    fun_prop

theorem R41_trueCenteredFactor_smooth (a : ℝ) :
    ContDiffOn ℝ ⊤ (fun v : ℝ×ℝ => R41_trueCenteredFactor a v.1 v.2) R41_tiltFrequencyDomain := by
  intro v hv
  obtain ⟨hp,hb,hy,hν⟩ := R41_tiltFrequency_base_smooth a v hv
  let z := fun x : ℝ×ℝ => (x.2:ℂ)*Complex.I
  have hz : ContDiffAt ℝ ⊤ z v := by unfold z; fun_prop
  have hN : ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ =>
    R41_centerNumerator a (tiltedActionP a x.1) (saddleMean a x.1) (z x)) v := by
    unfold R41_centerNumerator
    fun_prop
  have hD : ContDiffAt ℝ ⊤ (fun x : ℝ×ℝ => 1-(((1-x.1)⁻¹:ℝ):ℂ)*z x) v := by fun_prop
  have hn : 1-(((1-v.1)⁻¹:ℝ):ℂ)*z v ≠ 0 := R41_imag_axis_denom_ne _ _
  have hI := hD.inv hn
  simpa only [R41_trueCenteredFactor,R41_centerFactorComplex,div_eq_mul_inv,Pi.mul_apply,
    Pi.inv_apply,z] using (hN.mul hI).contDiffWithinAt

theorem R41_gaussianFactor_smooth (a : ℝ) :
    ContDiffOn ℝ ⊤ (fun v : ℝ×ℝ => R41_gaussianFactor a v.1 v.2) R41_tiltFrequencyDomain := by
  intro v hv
  obtain ⟨_,_,_,hν⟩ := R41_tiltFrequency_base_smooth a v hv
  apply ContDiffAt.contDiffWithinAt
  unfold R41_gaussianFactor R41_gaussianRaw
  fun_prop

theorem R41_trueCenteredFactor_gaussian_damping (a θ u : ℝ)
    (hθ0 : 0≤θ) (hθ1 : θ<1) (hu : |u|≤1) :
    ‖R41_trueCenteredFactor a θ u‖ ≤ Real.exp (-u^2/4) := by
  refine (R41_trueCenteredFactor_norm_bound a θ u hθ0 hθ1).trans ?_
  have hq : 0 ≤ u^2 := sq_nonneg _
  have h1 : u^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hl := Real.le_log_one_add_of_nonneg hq
  have hlow : u^2/2 ≤ 2*u^2/(u^2+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr h1),hq]
  have hx : 0 < 1+u^2 := by positivity
  have he : 1/Real.sqrt (1+u^2) = Real.exp (-Real.log (1+u^2)/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [he]
  exact Real.exp_le_exp.mpr (by linarith [hlow.trans hl])

theorem R41_gaussianFactor_damping (a θ u : ℝ) (hθ0 : 0≤θ) (hθ1 : θ<1) :
    ‖R41_gaussianFactor a θ u‖ ≤ Real.exp (-u^2/4) := by
  have h := tiltedVariance_one_le a θ hθ0 hθ1
  unfold R41_gaussianFactor R41_gaussianRaw
  rw [Complex.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  nlinarith only [sq_nonneg u, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg u)]

#print axioms R41_trueCenteredFactor_smooth
#print axioms R41_trueCenteredFactor_gaussian_damping
#print axioms R41_gaussianFactor_smooth
end StrongMaximalEndpoint
