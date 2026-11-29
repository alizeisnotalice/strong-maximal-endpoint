import StrongMaximal.ChangedActionR43IncrementMean
import StrongMaximal.ChangedActionSaddleJet

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

set_option maxHeartbeats 3200000 in
theorem R36_increment_second_moment (a : ℝ) :
    Integrable (fun z : ℝ => z^2) (incrementLaw a) ∧
    (∫ z : ℝ,z^2 ∂incrementLaw a)=tiltedVariance a 0+(actionMean a)^2 := by
  let M := mgf (fun z : ℝ => z) (incrementLaw a)
  let L := actionLogMGF a
  have hSet : Iio (1:ℝ) ⊆ integrableExpSet (fun z : ℝ => z) (incrementLaw a) :=
    fun θ ht => R43_increment_exp_integrable a θ ht
  have hm (θ : ℝ) (ht : θ<1) : Real.exp (L θ)=M θ := by
    have hI := R43_increment_exp_integrable a θ ht
    have hp := ENNReal.toReal_pos (actionMGF_pos a θ ht).ne' (actionMGF_ne_top a θ ht)
    change Real.exp (Real.log (actionMGF a θ).toReal) = _
    rw [Real.exp_log hp]
    unfold M actionMGF mgf weightExp
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z => Real.exp_nonneg _)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun z => Real.exp_nonneg _)
  have hE' (θ : ℝ) (ht : θ<1) : HasDerivAt M (Real.exp (L θ)*saddleMean a θ) θ := by
    have H : (fun θ => Real.exp (L θ)) =ᶠ[𝓝 θ] M := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact hm x hx
    exact (H.hasDerivAt_iff).1 ((saddleMean_hasDerivAt a θ ht).exp)
  have hG : deriv M =ᶠ[𝓝 (0:ℝ)] fun θ => Real.exp (L θ)*saddleMean a θ := by
    filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with θ ht
    exact (hE' θ ht).deriv
  have hi : (0:ℝ) ∈ interior (integrableExpSet (fun z : ℝ => z) (incrementLaw a)) :=
    interior_maximal hSet isOpen_Iio (by norm_num)
  have hI := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 2
  refine ⟨by simpa only [zero_mul,Real.exp_zero,mul_one] using hI,?_⟩
  have h := ((saddleMean_hasDerivAt a 0 (by norm_num)).exp).mul
    (R41_saddleMean_hasDerivAt_variance a 0 (by norm_num))
  have hL : L 0=0 := by unfold L; rw [actionLogMGF_split a 0 (by norm_num)]; simp
  have hM : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  change HasDerivAt (fun θ => Real.exp (L θ)*saddleMean a θ)
    (Real.exp (L 0)*saddleMean a 0*saddleMean a 0+Real.exp (L 0)*tiltedVariance a 0) 0 at h
  have H := ((hG.hasDerivAt_iff).2 h).deriv
  have hA : iteratedDeriv 2 M = deriv (deriv M) := by
    change iteratedDeriv (1+1) M = deriv (deriv M)
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  have hIter : iteratedDeriv 2 M 0 = (∫ z : ℝ,z^2 ∂incrementLaw a) := iteratedDeriv_mgf_zero hi 2
  rw [hA] at hIter
  refine hIter.symm.trans (H.trans ?_)
  change Real.exp (L 0)*saddleMean a 0*saddleMean a 0+Real.exp (L 0)*tiltedVariance a 0=_
  rw [hL,hM,Real.exp_zero,one_mul,one_mul]
  ring

theorem R36_increment_shifted_square (a u : ℝ) :
    Integrable (fun z : ℝ => (z-u)^2) (incrementLaw a) ∧
    (∫ z : ℝ,(z-u)^2 ∂incrementLaw a)=tiltedVariance a 0+(actionMean a-u)^2 := by
  obtain ⟨hi,hEq⟩ := R36_increment_second_moment a
  obtain ⟨hj,hM⟩ := R43_increment_mean a
  let A := fun z : ℝ => z^2
  let B := fun z : ℝ => (-2*u)*z
  let C := fun _ : ℝ => u^2
  have hA : Integrable A (incrementLaw a) := hi
  have hB : Integrable B (incrementLaw a) := hj.const_mul _
  have hC : Integrable C (incrementLaw a) := integrable_const _
  have e : (fun z : ℝ => (z-u)^2)=A+B+C := by funext z; unfold A B C; simp only [Pi.add_apply]; ring
  rw [e]
  refine ⟨(hA.add hB).add hC,?_⟩
  have e₁ : integral (incrementLaw a) (A+B+C) =
      integral (incrementLaw a) (A+B)+integral (incrementLaw a) C := integral_add (hA.add hB) hC
  have e₂ : integral (incrementLaw a) (A+B) =
      integral (incrementLaw a) A+integral (incrementLaw a) B := integral_add hA hB
  rw [e₁,e₂]
  unfold A B C
  rw [hEq,integral_const_mul,hM,integral_const]
  rw [Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  ring

#print axioms R36_increment_second_moment
#print axioms R36_increment_shifted_square
end StrongMaximalEndpoint
