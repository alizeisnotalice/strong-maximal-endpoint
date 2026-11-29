import StrongMaximal.ChangedActionTiltFourierEta
import StrongMaximal.TiltedPhysicalDerivative

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped ContDiff FourierTransform ENNReal

theorem R41_fourierJet_integrable (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12≤t) (hj : j≤3) (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) :
    Integrable (R41_fourierJetKernel a t k j x θ) := by
  obtain ⟨G,hI,hB⟩ := R41_fourier_parameter_majorant t k ht
  refine hI.mono' ((R41_fourierJet_continuous_freq a t k j x θ
    (h1.trans_lt (by norm_num))).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun u => by
    rw [R41_fourierJet_norm]
    exact hB a θ u j ha h0 h1 hj

theorem R41_actualCenteredDensity_continuous (a θ : ℝ) {k : ℕ} (hk : 0<k) :
    Continuous (actualCenteredTiltedDensity a θ k) := by
  unfold actualCenteredTiltedDensity
  exact continuous_const.mul ((actualTiltedStandardizedDensity_continuous a θ hk).comp (by fun_prop))

theorem R41_actualCenteredDensity_nonneg (a θ : ℝ) (k : ℕ) (hθ : θ<1) (x : ℝ) :
    0≤actualCenteredTiltedDensity a θ k x := by
  unfold actualCenteredTiltedDensity
  exact mul_nonneg (inv_nonneg.mpr (tiltedStandardDeviation_pos a θ (by omega) hθ).le)
    (actualTiltedStandardizedDensity_nonneg a θ k hθ _)

theorem R41_actualCenteredDensity_integrable (a θ : ℝ) {k : ℕ} (hk : 0<k) (hθ : θ<1) :
    Integrable (actualCenteredTiltedDensity a θ k) := by
  let s := tiltedStandardDeviation a θ (k+1)
  have hs : 0<s := tiltedStandardDeviation_pos a θ (by omega) hθ
  unfold actualCenteredTiltedDensity
  change Integrable (fun x => s⁻¹*actualTiltedStandardizedDensity a θ k (x/s))
  simp_rw [div_eq_mul_inv,mul_comm _ s⁻¹]
  exact (((integrable_comp_mul_left_iff _ (inv_ne_zero hs.ne')).2
    (actualTiltedStandardizedDensity_integrable a θ hk hθ)).const_mul _)

theorem R41_actual_centered_fourier (a θ : ℝ) {k : ℕ} (hk : 0<k) (hθ : θ<1) (v : ℝ) :
    𝓕 (fun x : ℝ => (actualCenteredTiltedDensity a θ k x:ℂ)) v =
      (R41_trueCenteredFactor a θ (-2*Real.pi*v))^(k+1) := by
  rw [← R41_charFun_centeredSum_eq_power a θ _ hθ,
    centeredTiltedSum_actual_density a θ hk hθ]
  exact density_charFun (R41_actualCenteredDensity_continuous a θ hk).measurable
    (R41_actualCenteredDensity_nonneg a θ k hθ) v

noncomputable def R41_centeredFourierJet (a : ℝ) (t k j : ℕ) (x θ : ℝ) : ℂ :=
  ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ, R41_fourierJetKernel a t k j x θ u

set_option maxHeartbeats 800000 in
/-- The Fourier kernel just differentiated is the physical tilted density,
with the correct nonstandardized frequency and 2π normalization. -/
theorem R41_actualCenteredDensity_fourier_value (a θ : ℝ) {k : ℕ} (hk : 12≤k+1)
    (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) (x : ℝ) :
    (actualCenteredTiltedDensity a θ k x:ℂ) = R41_centeredFourierJet a (k+1) 0 0 x θ := by
  let f := fun y : ℝ => (actualCenteredTiltedDensity a θ k y:ℂ)
  let c := (-2:ℝ)*Real.pi
  let K := R41_fourierJetKernel a (k+1) 0 0 x θ
  have hθ : θ<1 := h1.trans_lt (by norm_num)
  have hk' : 0<k := by omega
  have hf : Integrable f := (R41_actualCenteredDensity_integrable a θ hk' hθ).ofReal
  have hc : Continuous f :=
    Complex.continuous_ofReal.comp (R41_actualCenteredDensity_continuous a θ hk')
  have hc0 : c≠0 := by unfold c; linarith [Real.pi_pos]
  have hP : Integrable (fun u => (R41_trueCenteredFactor a θ u)^(k+1)) := by
    obtain ⟨G,hG,hB⟩ := R41_fourier_parameter_majorant (k+1) 0 (by omega)
    have hh := R41_eta_jet_continuous_freq (R41_trueCenteredFactor_joint_smooth.pow (k+1))
      a θ hθ 0
    refine hG.mono' ?_ ?_
    · simpa only [iteratedDeriv_zero] using hh.aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        have h := hB a θ u 0 ha h0 h1 (by omega)
        simpa only [iteratedDeriv_zero,pow_zero,one_mul] using h
  have hF : Integrable (𝓕 f) := by
    have hEq : 𝓕 f = fun v => (R41_trueCenteredFactor a θ (c*v))^(k+1) := by
      funext v
      exact R41_actual_centered_fourier a θ hk' hθ v
    rw [hEq]
    exact (integrable_comp_mul_left_iff
      (fun u : ℝ => (R41_trueCenteredFactor a θ u)^(k+1)) hc0).2 hP
  have hinv := congrFun (hc.fourierInv_fourier_eq hf hF) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hinv
  have hEq : (fun v : ℝ => Complex.exp (↑(-2*Real.pi*v*(-x))*Complex.I) • (𝓕 f) v) =
      fun v => K (c*v) := by
    funext v
    unfold K R41_fourierJetKernel R41_fourierCoefficient
    have hfV : (𝓕 f) v = (R41_trueCenteredFactor a θ (c*v))^(k+1) :=
      R41_actual_centered_fourier a θ hk' hθ v
    rw [hfV]
    simp only [pow_zero,mul_one,iteratedDeriv_zero,smul_eq_mul]
    unfold c
    push_cast
    congr 2
    ring
  have he : (∫ v : ℝ, K (c*v)) = R41_centeredFourierJet a (k+1) 0 0 x θ := by
    rw [Measure.integral_comp_mul_left]
    have hca : |c⁻¹|=(2*Real.pi)⁻¹ := by
      rw [abs_inv]
      unfold c
      rw [abs_mul,abs_of_pos Real.pi_pos]
      norm_num
    rw [hca]
    rfl
  exact (hinv.symm.trans (congrArg (fun g : ℝ→ℂ => ∫ u, g u) hEq)).trans he

#print axioms R41_actualCenteredDensity_fourier_value
end StrongMaximalEndpoint
