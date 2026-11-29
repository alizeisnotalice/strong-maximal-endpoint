import StrongMaximal.ChangedActionR36SourceLedger

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R36_backward_exp_measure (F : ℝ→ℝ) (hF : Measurable F) (r : ℝ) :
    R36_exponentialBackward F r=∫ z,F (r-z) ∂expMeasure 1 := by
  let G := fun u : ℝ => Real.exp u*F u
  have hEmb : MeasurableEmbedding (fun z : ℝ => r-z) := (Homeomorph.subLeft r).toMeasurableEquiv.measurableEmbedding
  have hp : (fun z : ℝ => r-z) ⁻¹' Iic r = Ici (0:ℝ) := by
    ext z
    change r-z≤r ↔ 0≤z
    constructor <;> intro H <;> linarith only [H]
  have h := ((volume:Measure ℝ).measurePreserving_sub_left r).setIntegral_preimage_emb hEmb G (Iic r)
  rw [hp] at h
  unfold R36_exponentialBackward
  change Real.exp (-r)*(∫ u in Iic r,G u)=_
  rw [← h,← integral_const_mul]
  change _=∫ z,F (r-z) ∂(volume.withDensity (gammaPDF 1 1))
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=volume)
    measurable_exp_one_density (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  change (Ici (0:ℝ)).indicator (fun z => Real.exp (-r)*G (r-z)) z =
    (gammaPDF 1 1 z).toReal*F (r-z)
  by_cases hz : 0≤z
  · rw [indicator_of_mem (show z∈Ici (0:ℝ) from hz),exp_one_density,ite_eq_left hz,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    dsimp [G]
    rw [← mul_assoc,← Real.exp_add,show -r+(r-z) = -z by ring]
  · rw [indicator_of_notMem (show z∉Ici (0:ℝ) from hz),exp_one_density,ite_eq_right hz,ENNReal.toReal_zero,zero_mul]

theorem R36_parametricKernel_eq_actual (F : ℝ→ℝ) (hF : Measurable F) (r c : ℝ)
    (hI : ∀ x, Integrable (fun z : ℝ => F (x-z)) (expMeasure 1)) :
    R36_parametricKernel F r c=∫ z,F (r-z) ∂incrementLaw c := by
  unfold R36_parametricKernel
  rw [R36_backward_exp_measure F hF r,R36_backward_exp_measure F hF (r-c)]
  let G := fun z : ℝ => F (r-z)
  have hg : Measurable G := hF.comp (by fun_prop)
  have hm : Measurable (fun z : ℝ => z+c) := by fun_prop
  have hA : Integrable G (expMeasure 1) := hI r
  have hB : Integrable G ((expMeasure 1).map (fun z => z+c)) := by
    apply (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).2
    have E : G ∘ (fun z => z+c) = fun z => F (r-c-z) := by funext z; unfold G Function.comp; congr 1; ring
    rw [E]
    exact hI (r-c)
  change _=∫ z,G z ∂incrementLaw c
  unfold incrementLaw
  rw [integral_add_measure (hA.smul_measure ENNReal.ofReal_ne_top) (hB.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_map hm.aemeasurable hg.aestronglyMeasurable]
  rw [ENNReal.toReal_ofReal (show 0≤1-(1+Real.exp c)⁻¹ from sub_nonneg.mpr (actionP_le_one c)),
    ENNReal.toReal_ofReal (show 0≤(1+Real.exp c)⁻¹ from (actionP_pos c).le)]
  simp only [smul_eq_mul]
  have E : (fun z => G ((fun z => z+c) z)) = fun z => F (r-c-z) := by funext z; unfold G; congr 1; ring
  rw [E]
  rfl

theorem R36_actual_kernel_action_deriv (F : ℝ→ℝ) (hF : Continuous F)
    (hI : ∀ x, IntegrableOn (fun u : ℝ => Real.exp u*F u) (Iic x))
    (hE : ∀ x, Integrable (fun z : ℝ => F (x-z)) (expMeasure 1)) (r c : ℝ) :
    HasDerivAt (fun c => ∫ z,F (r-z) ∂incrementLaw c)
      (actionP c*((∫ z,F (r-z) ∂incrementLaw c)-F (r-c))) c := by
  have eq : R36_parametricKernel F r = fun c => ∫ z,F (r-z) ∂incrementLaw c :=
    funext (fun c => R36_parametricKernel_eq_actual F hF.measurable r c hE)
  simpa only [eq] using R36_parametricKernel_hasDerivAt F hF hI r c

theorem R36_actual_kernel_action_second (F : ℝ→ℝ) (hF : Continuous F)
    (hI : ∀ x, IntegrableOn (fun u : ℝ => Real.exp u*F u) (Iic x))
    (hE : ∀ x, Integrable (fun z : ℝ => F (x-z)) (expMeasure 1)) (r c D : ℝ)
    (hD : HasDerivAt F D (r-c)) :
    HasDerivAt (deriv (fun c => ∫ z,F (r-z) ∂incrementLaw c))
      (actionP c*((2*actionP c-1)*((∫ z,F (r-z) ∂incrementLaw c)-F (r-c))+D)) c := by
  have eq : R36_parametricKernel F r = fun c => ∫ z,F (r-z) ∂incrementLaw c :=
    funext (fun c => R36_parametricKernel_eq_actual F hF.measurable r c hE)
  simpa only [eq] using R36_parametricKernel_second_action F hF hI r c D hD

#print axioms R36_backward_exp_measure
#print axioms R36_actual_kernel_action_deriv
#print axioms R36_actual_kernel_action_second
end StrongMaximalEndpoint
