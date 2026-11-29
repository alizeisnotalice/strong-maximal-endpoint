import StrongMaximal.ChangedActionR43Initialization
import Mathlib.Probability.Moments.MGFAnalytic

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem R43_increment_exp_integrable (a θ : ℝ) (ht : θ<1) :
    Integrable (fun z : ℝ => Real.exp (θ*z)) (incrementLaw a) := by
  refine ⟨(by fun_prop : Measurable (fun z : ℝ => Real.exp (θ*z))).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_pos (Real.exp_pos _)]
  rw [incrementLaw_mgf a ht]
  exact ENNReal.ofReal_lt_top

theorem R43_increment_mean (a : ℝ) :
    Integrable (fun z : ℝ => z) (incrementLaw a) ∧
      (∫ z : ℝ,z ∂incrementLaw a)=actionMean a := by
  have hSet : Iio (1:ℝ) ⊆ integrableExpSet (fun z : ℝ => z) (incrementLaw a) :=
    fun θ ht => R43_increment_exp_integrable a θ ht
  have h0 : (0:ℝ) ∈ interior (integrableExpSet (fun z : ℝ => z) (incrementLaw a)) :=
    interior_maximal hSet isOpen_Iio (by norm_num)
  have hi0 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 1
  have hi : Integrable (fun z : ℝ => z) (incrementLaw a) := by simpa using hi0
  have hh : (fun θ => Real.exp (actionLogMGF a θ)) =ᶠ[𝓝 0] mgf (fun z : ℝ => z) (incrementLaw a) := by
    filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with θ ht
    have hI := R43_increment_exp_integrable a θ ht
    have hp := ENNReal.toReal_pos (actionMGF_pos a θ ht).ne' (actionMGF_ne_top a θ ht)
    change Real.exp (Real.log (actionMGF a θ).toReal) = _
    rw [Real.exp_log hp]
    unfold actionMGF mgf weightExp
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z => Real.exp_nonneg _)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun z => Real.exp_nonneg _)
  have hOne : actionLogMGF a 0=0 := by rw [actionLogMGF_split a 0 (by norm_num)]; simp
  have hD := (saddleMean_hasDerivAt a 0 (by norm_num)).exp
  rw [hOne,Real.exp_zero,one_mul] at hD
  have h := (hh.hasDerivAt_iff).1 hD
  have hMean := deriv_mgf_zero h0
  rw [h.deriv] at hMean
  have hC : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  exact ⟨hi,hMean.symm.trans hC⟩

#print axioms R43_increment_exp_integrable
#print axioms R43_increment_mean
end StrongMaximalEndpoint
