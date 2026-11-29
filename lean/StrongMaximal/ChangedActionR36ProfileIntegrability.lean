import StrongMaximal.ChangedActionR36CorrectedProfile

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory

theorem R36_left_affine_weighted_integrable {F : ℝ→ℝ} (hF : Continuous F) (P Q : ℝ)
    (hLin : ∀ u<0, F u=P+Q*u) (x : ℝ) :
    IntegrableOn (fun u => Real.exp u*F u) (Iic x) := by
  have hG : Continuous (fun u => Real.exp u*F u) := Real.continuous_exp.mul hF
  have H₀ : IntegrableOn (fun u => Real.exp u*F u) (Iio 0) := by
    have hb := ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/2) 0).mono_set Iio_subset_Iic_self).const_mul
      (|P|+2*|Q|)
    refine hb.mono' hG.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Iio] with u hu
    change u<0 at hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),hLin u hu]
    have hpos : 0< -u/2 := by linarith
    have hOne : 1≤Real.exp (-u/2) := Real.one_le_exp_iff.mpr hpos.le
    have hU : |u|≤2*Real.exp (-u/2) := by
      rw [abs_of_neg hu]
      linarith only [Real.add_one_le_exp (-u/2)]
    have hM : |P+Q*u|≤ (|P|+2*|Q|)*Real.exp (-u/2) := by
      calc
        _ ≤ |P|+|Q*u| := abs_add_le _ _
        _ = |P|+|Q| *|u| := by rw [abs_mul]
        _ ≤ _ := by
          have h₁ := mul_le_mul_of_nonneg_left hOne (abs_nonneg P)
          have h₂ := mul_le_mul_of_nonneg_left hU (abs_nonneg Q)
          nlinarith only [h₁,h₂]
    refine (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans_eq ?_
    have e : Real.exp u*Real.exp (-u/2)=Real.exp ((1/2:ℝ)*u) := by rw [← Real.exp_add]; congr 1; ring
    change _=(|P|+2*|Q|)*Real.exp ((1/2:ℝ)*u)
    rw [← e]
    ring
  have H₁ := hG.continuousOn.integrableOn_compact (μ:=volume) (K:=Icc (0:ℝ) (max 0 x)) isCompact_Icc
  refine (H₀.union H₁).mono_set ?_
  intro u hu
  by_cases he : u<0
  · exact Or.inl he
  · exact Or.inr ⟨le_of_not_gt he,hu.trans (le_max_right _ _)⟩

theorem R36_left_affine_increment_integrable {F : ℝ→ℝ} (hF : Continuous F) (P Q : ℝ)
    (hLin : ∀ u<0, F u=P+Q*u) (x c : ℝ) (hc : 0≤c) :
    Integrable (fun z => F (x-z)) (incrementLaw c) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) (max 0 x))).bddAbove_image
    (hF.abs.continuousOn)
  let C := |M|+|P|+|Q| *(|x|+4)
  rw [← R41_tiltedIncrement_zero c]
  apply tiltedIncrement_expGrowth_integrable c 0 C hc le_rfl (by norm_num) (by unfold C; positivity)
    (fun z => F (x-z)) (hF.measurable.comp (by fun_prop))
  intro z hz
  have hExp : 1≤Real.exp ((1/4:ℝ)*z) := Real.one_le_exp_iff.mpr (by positivity)
  have hZ : z≤4*Real.exp ((1/4:ℝ)*z) := by linarith only [Real.add_one_le_exp ((1/4:ℝ)*z)]
  by_cases h : x-z<0
  · rw [hLin _ h]
    have e := abs_add_le P (Q*(x-z))
    rw [abs_mul] at e
    have hZ' : |x-z|≤(|x|+4)*Real.exp ((1/4:ℝ)*z) := by
      have h₁ := mul_le_mul_of_nonneg_left hExp (abs_nonneg x)
      have h₂ := abs_sub x z
      rw [abs_of_nonneg hz] at h₂
      nlinarith only [h₁,h₂,hZ]
    have HH := mul_le_mul_of_nonneg_left hZ' (abs_nonneg Q)
    have HH' := mul_le_mul_of_nonneg_left hExp (abs_nonneg P)
    unfold C
    nlinarith only [e,HH,HH',mul_nonneg (abs_nonneg M) (Real.exp_pos ((1/4:ℝ)*z)).le]
  · have hm : x-z∈Icc (0:ℝ) (max 0 x) :=
      ⟨le_of_not_gt h,(sub_le_self x hz).trans (le_max_right _ _)⟩
    have hh : |F (x-z)|≤M := hM ⟨x-z,hm,rfl⟩
    have hC : |M|≤C := by
      unfold C
      nlinarith only [abs_nonneg P,mul_nonneg (abs_nonneg Q) (by positivity : 0≤ |x|+4)]
    have hI := mul_le_mul_of_nonneg_left hExp (show 0≤C by unfold C; positivity)
    exact (hh.trans ((le_abs_self M).trans hC)).trans (by simpa only [mul_one] using hI)

theorem R36_corrected_action_derivative (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r c : ℝ) :
    let F := R36_correctedReal a ℓ α s N t
    HasDerivAt (fun c => ∫ z,F (r-z) ∂incrementLaw c)
      (actionP c*((∫ z,F (r-z) ∂incrementLaw c)-F (r-c))) c := by
  intro F
  let P := 1+(t:ℝ)*actionMean a/N
  let Q := -(1/(N:ℝ))
  have H (u : ℝ) (hu : u<0) : F u=P+Q*u := by
    rw [show F u=R36_correctedReal a ℓ α s N t u from rfl,R36_correctedReal_left_affine a ℓ α μ s ha hμ hN t hu]
    unfold P Q
    ring
  have hF := R36_correctedReal_continuous a ℓ α μ s ha hμ hN ht
  apply R36_actual_kernel_action_deriv F hF (R36_left_affine_weighted_integrable hF P Q H)
  intro x
  rw [← incrementLaw_zero]
  exact R36_left_affine_increment_integrable hF P Q H x 0 le_rfl

#print axioms R36_left_affine_weighted_integrable
#print axioms R36_corrected_action_derivative
end StrongMaximalEndpoint
