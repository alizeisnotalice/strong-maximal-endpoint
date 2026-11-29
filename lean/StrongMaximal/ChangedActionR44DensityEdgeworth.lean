import StrongMaximal.ChangedActionR44ActualEdgeworth
import StrongMaximal.ChangedActionDenominator
import StrongMaximal.ChangedActionFloorGate

namespace StrongMaximalEndpoint

/-- The order-zero Fourier estimate for the real physical reference
density, not a normalized candidate density. -/
theorem R44_actual_physical_density_edgeworth (a r : ℝ) (m : ℕ) (hm : 3 ≤ m)
    (ha : |a| ≤ 3) (hCut : (16:ℝ)^6 ≤ ((m+3:ℕ):ℝ)) :
    let t : ℕ := m+3
    let S := tiltedStandardDeviation a 0 t
    let z := (r-(t:ℝ)*actionMean a)/S
    |R41_referenceDensity a t r-S⁻¹*edgeRef (tiltedSkewness a 0 t) z|≤
      R41_zeroConst/((t:ℝ)*(2*Real.pi*S)) := by
  intro t S z
  have hS : 0<S := tiltedStandardDeviation_pos a 0 (by unfold t; omega) (by norm_num)
  let d := r-(t:ℝ)*actionMean a
  have h₀ := actualCenteredTiltedDensity_value_error a 0 m ha le_rfl (by norm_num)
    (R41_tail_cutoff_one_le hCut) d
  change |actualCenteredTiltedDensity a 0 (m+2) d-S⁻¹*edgeRef (tiltedSkewness a 0 t) (d/S)|≤
    tiltedZeroBudget a 0 m/(2*Real.pi*S) at h₀
  have K := R41_tiltedZeroBudget_le a 0 m hm ha (by norm_num)
  have hR : R41_referenceDensity a t r=actualCenteredTiltedDensity a 0 (m+2) d := by
    have e : R41_referenceDensity a t=R41_physicalDensity a 0 (m+2) := by
      unfold t
      change R41_referenceDensity a ((m+1)+2)=R41_physicalDensity a 0 ((m+1)+1)
      rfl
    have haM : actionMGF a 0=1 := by simp [actionMGF,weightExp]
    have hsM : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
    rw [e]
    simp only [R41_physicalDensity,haM,one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,
      ENNReal.ofReal_one,one_mul,ENNReal.toReal_one,hsM,show m+2+1=t by unfold t; omega,d]
  rw [hR]
  refine h₀.trans ?_
  refine (div_le_div_of_nonneg_right K (by positivity [Real.pi_pos])).trans_eq ?_
  rw [div_div]

#print axioms R44_actual_physical_density_edgeworth
end StrongMaximalEndpoint
