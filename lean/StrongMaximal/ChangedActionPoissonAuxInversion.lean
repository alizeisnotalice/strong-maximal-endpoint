import StrongMaximal.ChangedActionPoissonAuxDensity

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped MeasureTheory ENNReal FourierTransform

theorem R41_auxPhysicalDensity_integrable (a θ : ℝ) (hθ : θ < 1) {j : ℕ} (hj : 0 < j)
    (k t : ℕ) (b : ℝ) :
    Integrable (R41_auxPhysicalDensity a θ j k t b) := by
  let μ := R41_rateOneAux a θ j k
  letI : IsProbabilityMeasure (gammaMeasure ((j:ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  letI : IsProbabilityMeasure μ := by unfold μ R41_rateOneAux; infer_instance
  letI : IsProbabilityMeasure (μ.map (R41_auxAffine a θ t b)) :=
    (Measure.isProbabilityMeasure_map_iff
      (show Measurable (R41_auxAffine a θ t b) by unfold R41_auxAffine; fun_prop).aemeasurable).2 inferInstance
  refine ⟨(R41_auxPhysicalDensity_continuous a θ j k t b).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (R41_auxPhysicalDensity_nonneg a θ hθ j k t b _)]
  have h := congrArg (fun m : Measure ℝ => m univ) (R41_auxPhysicalDensity_law a θ hθ hj k t b)
  change (μ.map (R41_auxAffine a θ t b)) univ = _ at h
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

noncomputable def R41_auxFourierKernel (a θ b : ℝ) (k t : ℕ) (u : ℝ) : ℂ :=
  (R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ)^2 *
    Complex.exp ((u:ℂ)*((b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ):ℂ)*Complex.I)

theorem R41_expPole_norm_le_one (θ u : ℝ) (hθ : θ < 1) :
    ‖R41_expPole u θ‖ ≤ 1 := by
  have h := sub_pos.mpr hθ
  letI : IsProbabilityMeasure (expMeasure (1-θ)) := isProbabilityMeasure_expMeasure h
  have e : charFun (expMeasure (1-θ)) u = R41_expPole u θ := by
    rw [exp_rate_charFun h]
    simp only [Complex.ofReal_sub, Complex.ofReal_one,R41_expPole,R41_outerDen]
  rw [← e]
  exact norm_charFun_le_one u

theorem R41_auxFourier_integrable (a θ b : ℝ) (k t : ℕ)
    (ht : 12 ≤ k+1) (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) :
    Integrable (R41_auxFourierKernel a θ b k t) := by
  have hθ : θ < 1 := by linarith
  have hP := R41_fourierJet_integrable a (k+1) 0 0 0 θ (by simpa using ht)
    (by decide) ha h0 h1
  have hF : Integrable (fun u : ℝ => (R41_trueCenteredFactor a θ u)^(k+1)) := by
    have ee : R41_fourierJetKernel a (k+1) 0 0 0 θ = (fun u => (R41_trueCenteredFactor a θ u)^(k+1)) := by
      funext u
      simp [R41_fourierJetKernel,R41_fourierCoefficient]
    rwa [← ee]
  have hMeas : AEStronglyMeasurable (R41_auxFourierKernel a θ b k t) volume := by
    have hEq : R41_auxFourierKernel a θ b k t =
        charFun ((R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)) :=
      funext (fun u => (R41_aux_extra_gamma_char a θ u b hθ k t).symm)
    let μ := R41_rateOneAux a θ (k+2) (k+1)
    letI : IsProbabilityMeasure (gammaMeasure (((k+2:ℕ):ℝ)+1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    letI : IsProbabilityMeasure μ := by unfold μ R41_rateOneAux; infer_instance
    letI : IsProbabilityMeasure (μ.map (R41_auxAffine a θ t b)) :=
      (Measure.isProbabilityMeasure_map_iff
        (show Measurable (R41_auxAffine a θ t b) by unfold R41_auxAffine; fun_prop).aemeasurable).2 inferInstance
    rw [hEq]
    change AEStronglyMeasurable (charFun (μ.map (R41_auxAffine a θ t b))) volume
    exact stronglyMeasurable_charFun.aestronglyMeasurable
  refine hF.norm.mono' hMeas (Eventually.of_forall fun u => ?_)
  unfold R41_auxFourierKernel
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  have hE : ‖Complex.exp ((u:ℂ)*((b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ):ℂ)*Complex.I)‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [hE,mul_one]
  have h := pow_le_pow_left₀ (norm_nonneg _) (R41_expPole_norm_le_one θ u hθ) 2
  rw [one_pow] at h
  exact mul_le_of_le_one_right (by positivity) h

theorem R41_auxPhysicalDensity_invert_center (a θ b : ℝ) (k t : ℕ)
    (ht : 12 ≤ k+1) (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) :
    (R41_auxPhysicalDensity a θ (k+2) (k+1) t b 0:ℂ) =
      ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ, R41_auxFourierKernel a θ b k t u := by
  let f := fun x => (R41_auxPhysicalDensity a θ (k+2) (k+1) t b x:ℂ)
  let c := (-2:ℝ)*Real.pi
  let K := R41_auxFourierKernel a θ b k t
  have hθ : θ < 1 := by linarith
  have hc0 : c ≠ 0 := by unfold c; linarith [Real.pi_pos]
  have hf : Integrable f := (R41_auxPhysicalDensity_integrable a θ hθ (by omega) _ t b).ofReal
  have hC : Continuous f := Complex.continuous_ofReal.comp (R41_auxPhysicalDensity_continuous a θ _ _ t b)
  have e : 𝓕 f = fun v => K (c*v) :=
    funext (R41_auxPhysicalDensity_fourier a θ b hθ k t)
  have hF : Integrable (𝓕 f) := by
    rw [e]
    exact (integrable_comp_mul_left_iff K hc0).2
      (R41_auxFourier_integrable a θ b k t ht ha h0 h1)
  have h := congrFun (hC.fourierInv_fourier_eq hf hF) 0
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  simp only [neg_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
  rw [e,Measure.integral_comp_mul_left] at h
  have hca : |c⁻¹| = (2*Real.pi)⁻¹ := by
    rw [abs_inv]
    unfold c
    rw [abs_mul,abs_of_pos Real.pi_pos]
    norm_num
  rw [hca] at h
  exact h.symm

#print axioms R41_auxPhysicalDensity_invert_center
end StrongMaximalEndpoint
