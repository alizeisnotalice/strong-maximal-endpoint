import StrongMaximal.ChangedActionTiltDirectional

namespace StrongMaximalEndpoint
open Complex Set
open scoped ContDiff
abbrev R41_SpectralPoint := ℝ × (ℝ × ℝ)
def R41_jointDomain : Set R41_SpectralPoint := {v | v.2.1<1}

theorem R41_jointDomain_open : IsOpen R41_jointDomain :=
  isOpen_Iio.preimage (continuous_fst.comp continuous_snd)

theorem R41_actionP_contDiff : ContDiff ℝ ⊤ actionP := by
  unfold actionP
  exact (show ContDiff ℝ ⊤ (fun a : ℝ => 1+Real.exp a) by fun_prop).inv
    (fun a => (by positivity : 0 < 1+Real.exp a).ne')

theorem R41_joint_posterior_smooth :
    ContDiff ℝ ⊤ (fun v : R41_SpectralPoint => tiltedActionP v.1 v.2.1) := by
  have hP : ContDiff ℝ ⊤ (fun v : R41_SpectralPoint => actionP v.1) :=
    R41_actionP_contDiff.comp contDiff_fst
  have hB (v : R41_SpectralPoint) :
      1+actionP v.1*(Real.exp (v.1*v.2.1)-1) ≠ 0 := by
    have hn := (R36_bernoulliNormalizer_pos v.1 v.2.1).ne'
    convert hn using 1
    unfold R36_bernoulliNormalizer
    ring
  unfold tiltedActionP
  exact (show ContDiff ℝ ⊤ (fun v : R41_SpectralPoint => actionP v.1*Real.exp (v.1*v.2.1))
    by fun_prop).div (show ContDiff ℝ ⊤ (fun v : R41_SpectralPoint =>
      1+actionP v.1*(Real.exp (v.1*v.2.1)-1)) by fun_prop) hB

theorem R41_joint_spectral_base (v : R41_SpectralPoint) (hv : v∈R41_jointDomain) :
    ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => tiltedActionP x.1 x.2.1) v ∧
    ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => (1-x.2.1)⁻¹) v ∧
    ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => saddleMean x.1 x.2.1) v ∧
    ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => tiltedVariance x.1 x.2.1) v := by
  have hp := R41_joint_posterior_smooth.contDiffAt (x:=v)
  have hb : ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => (1-x.2.1)⁻¹) v :=
    (show ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => 1-x.2.1) v by fun_prop).inv
      (sub_pos.mpr (show v.2.1<1 from hv)).ne'
  refine ⟨hp,hb,?_,?_⟩
  · unfold saddleMean
    fun_prop
  · unfold tiltedVariance
    fun_prop

attribute [local fun_prop] R41_ofReal_contDiff

theorem R41_trueCenteredFactor_joint_smooth :
    ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint => R41_trueCenteredFactor v.1 v.2.1 v.2.2)
      R41_jointDomain := by
  intro v hv
  obtain ⟨hp,hb,hy,hν⟩ := R41_joint_spectral_base v hv
  let z := fun x : R41_SpectralPoint => (x.2.2:ℂ)*Complex.I
  have hz : ContDiffAt ℝ ⊤ z v := by unfold z; fun_prop
  have hN : ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint =>
    R41_centerNumerator x.1 (tiltedActionP x.1 x.2.1) (saddleMean x.1 x.2.1) (z x)) v := by
    unfold R41_centerNumerator
    fun_prop
  have hD : ContDiffAt ℝ ⊤ (fun x : R41_SpectralPoint => 1-(((1-x.2.1)⁻¹:ℝ):ℂ)*z x) v := by fun_prop
  have hn : 1-(((1-v.2.1)⁻¹:ℝ):ℂ)*z v ≠ 0 := R41_imag_axis_denom_ne _ _
  have hI := hD.inv hn
  simpa only [R41_trueCenteredFactor,R41_centerFactorComplex,div_eq_mul_inv,Pi.mul_apply,
    Pi.inv_apply,z] using (hN.mul hI).contDiffWithinAt

theorem R41_gaussianFactor_joint_smooth :
    ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint => R41_gaussianFactor v.1 v.2.1 v.2.2)
      R41_jointDomain := by
  intro v hv
  obtain ⟨_,_,_,hν⟩ := R41_joint_spectral_base v hv
  apply ContDiffAt.contDiffWithinAt
  unfold R41_gaussianFactor R41_gaussianRaw
  fun_prop

#print axioms R41_trueCenteredFactor_joint_smooth
#print axioms R41_gaussianFactor_joint_smooth
end StrongMaximalEndpoint
