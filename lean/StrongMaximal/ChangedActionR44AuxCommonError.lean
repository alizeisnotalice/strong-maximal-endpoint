import StrongMaximal.ChangedActionR44AuxiliaryCommonLaw

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory

set_option maxHeartbeats 10000000 in
theorem R44_gamma_two_first_abs :
    Integrable (fun z : ℝ => |z|) (gammaMeasure (2:ℝ) 1) ∧
      (∫ z : ℝ,|z| ∂gammaMeasure (2:ℝ) 1)=2 := by
  let μ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (by norm_num)
  have e : μ∗μ=gammaMeasure 2 1 := by
    unfold μ
    simpa only [show expMeasure 1=gammaMeasure (1:ℝ) 1 by rfl,Nat.cast_zero,zero_add,
      show (0+1:ℕ)=1 by decide,Nat.cast_one,one_add_one_eq_two] using gamma_int_conv_exp 0
  obtain ⟨hI,hM⟩ := R43_increment_mean 0
  have hI' : Integrable (fun z : ℝ => z) μ := by unfold μ; rwa [← incrementLaw_zero]
  have hM' : (∫ z : ℝ,z ∂μ)=1 := by
    unfold μ
    rw [← incrementLaw_zero,hM]
    simp [actionMean]
  have supp : ∀ᵐ z ∂μ, 0≤z := by unfold μ; rw [← incrementLaw_zero]; exact R41_increment_nonneg_ae le_rfl
  let A := fun z : ℝ×ℝ => z.1+z.2
  have hA : Measurable A := by unfold A; fun_prop
  have hμA : IsProbabilityMeasure (μ.prod μ) := by infer_instance
  have hFA : ∀ᵐ z ∂μ.prod μ, 0 ≤ A z := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hA)]
    filter_upwards [supp] with u hu
    filter_upwards [supp] with v hv
    exact add_nonneg hu hv
  have hIA : Integrable A (μ.prod μ) := (hI'.comp_fst μ).add (hI'.comp_snd μ)
  have hConv : gammaMeasure (2:ℝ) 1=(μ.prod μ).map A := e.symm
  rw [hConv]
  constructor
  · apply (integrable_map_measure continuous_abs.aestronglyMeasurable hA.aemeasurable).2
    exact hIA.abs
  · rw [integral_map hA.aemeasurable continuous_abs.aestronglyMeasurable]
    have H : (fun z : ℝ×ℝ => |A z|)=ᵐ[μ.prod μ] A := by
      filter_upwards [hFA] with z hz
      exact abs_of_nonneg hz
    rw [integral_congr_ae H]
    unfold A
    rw [integral_add (hI'.comp_fst μ) (hI'.comp_snd μ),integral_fun_fst (fun z : ℝ => z),integral_fun_snd (fun z : ℝ => z),hM',
      probReal_univ,one_smul]
    norm_num

set_option maxHeartbeats 12000000 in
/-- The common Gamma comparison loses only O(1/t) in absolute density.
Its proof uses a real probability measure, not a formal Fourier ratio. -/
theorem R44_actual_auxiliary_common_gamma_error (a q b : ℝ) (n t : ℕ)
    (hq : 0 ≤ q) (hq' : q ≤ 1/12) (ha : |(1+q)*a| ≤ 3) :
    let θ := -q
    let D := b+((n+16:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ
    let g := actualCenteredTiltedDensity a θ (n+15)
    ∀ x : ℝ, |R41_auxPhysicalDensity a θ (n+17) (n+16) t b x-g x| ≤
      (32*R41_densityConst 1/((n+16:ℕ):ℝ))*(2+ |D|) := by
  intro θ D g x
  let γ := gammaMeasure (2:ℝ) 1
  let T := ((n+16:ℕ):ℝ)
  let X := fun z => (1-θ)⁻¹*z+D
  let C := 32*R41_densityConst 1/T
  have hT : 0<T := by unfold T; positivity
  have hC : 0 ≤ C := by unfold C R41_densityConst; positivity [Real.pi_pos]
  haveI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hθ : 0<1-θ := by unfold θ; linarith only [hq]
  have hS : 0 ≤ (1-θ)⁻¹ := by positivity
  have hS' : (1-θ)⁻¹ ≤ 1 := by
    have h : 1 ≤ 1-θ := by unfold θ; linarith only [hq]
    have H := inv_anti₀ (show (0:ℝ)<1 by norm_num) h
    simpa only [inv_one] using H
  obtain ⟨hsm,hr⟩ := R43_signed_spatial_density_jets a q n hq hq' ha
  have H₁ (v : ℝ) : |deriv g v|≤C := by
    have H := hr 1 (by decide) v
    change |iteratedDeriv 1 g v|≤32*R41_densityConst 1/(Real.sqrt T)^(1+1) at H
    rw [iteratedDeriv_one,show (1:ℕ)+1=2 by decide,Real.sq_sqrt hT.le] at H
    exact H
  have H₀ (v : ℝ) : |g v|≤32*R41_densityConst 0/Real.sqrt T := by
    have H := hr 0 (by decide) v
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using H
  have hLip (z : ℝ) : |g (x-X z)-g x|≤ C*(|z|+ |D|) := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le (f:=g)
      (fun v _ => hsm.differentiable (by decide) v)
      (fun v _ => by rw [Real.norm_eq_abs]; exact H₁ v)
      (convex_univ : Convex ℝ (univ:Set ℝ)) (mem_univ x) (mem_univ (x-X z))
    simp only [Real.norm_eq_abs,sub_sub_cancel_left,abs_neg] at H
    have hh : |X z| ≤ |z|+ |D| := by
      unfold X
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hS]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hS' (abs_nonneg z)) le_rfl
    exact H.trans (mul_le_mul_of_nonneg_left hh hC)
  have hG : Integrable (fun z => g (x-X z)) γ := by
    refine Integrable.of_bound (hsm.continuous.measurable.comp (by unfold X; fun_prop)).aestronglyMeasurable
      (32*R41_densityConst 0/Real.sqrt T) ?_
    exact Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact H₀ (x-X z))
  have hR : Integrable (fun z => g (x-X z)-g x) γ := hG.sub (integrable_const _)
  obtain ⟨hGamma,hMean⟩ := R44_gamma_two_first_abs
  have hb : Integrable (fun z => C*(|z|+ |D|)) γ := (hGamma.add (integrable_const _)).const_mul _
  have hbV : (∫ z,C*(|z|+ |D|) ∂γ)=C*(2+ |D|) := by
    rw [integral_const_mul,integral_add hGamma (integrable_const _),hMean,integral_const,
      probReal_univ,one_smul]
  have hA := R44_actual_auxiliary_common_gamma_density a q b n t hq hq' ha x
  change R41_auxPhysicalDensity a θ (n+17) (n+16) t b x=(∫ z,g (x-X z) ∂γ) at hA
  rw [hA]
  have he : (∫ z,g (x-X z) ∂γ)-g x=∫ z,g (x-X z)-g x ∂γ := by
    rw [integral_sub hG (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← hbV]
  exact integral_mono hR.norm hb (fun z => by rw [Real.norm_eq_abs]; exact hLip z)

#print axioms R44_gamma_two_first_abs
#print axioms R44_actual_auxiliary_common_gamma_error
end StrongMaximalEndpoint
