import StrongMaximal.ChangedActionR40OptimalMGF
import StrongMaximal.ChangedActionR40PhaseLower
import StrongMaximal.ChangedActionR40Prefactor

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

/-- Evaluate the outer infimum at the actual reference tilt. This is
enough on the clipping interface; no optimized tilt or minimizer is needed. -/
theorem R40_clip_compare_at_tilt (a ℓ α κ θ D : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ)
    (ht : 0<t) (hθ : θ<1) (hθN : 1/(N:ℝ)≤θ) (hr : r=(t:ℝ)*saddleMean a θ)
    (hM : optimalActionMGF θ≤actionMGF a θ*ENNReal.ofReal (Real.exp D))
    (hPref : R40_prefactor/(t:ℝ)≤(centeredWeightedPayoff a θ N t 0).toReal)
    (hPhase : (t:ℝ)*D+Real.log ((t:ℝ)/R40_prefactor)≤R41_actualPhase a ℓ α s N t r) :
    outerRightBarrier N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  let W := R41_actualPhase a ℓ α s N t r
  let A := actionMGF a θ^t*weightExp (-θ*r)
  let V := centeredWeightedPayoff a θ N t 0
  have ht0 : 0<(t:ℝ) := by exact_mod_cast ht
  have href : referencePayoff a N t r=A*V := by
    rw [referencePayoff_centeredTilt a θ N t hθ r,show r-(t:ℝ)*saddleMean a θ=0 by linarith only [hr]]
  have hOpt : outerRightBarrier N t r≤
      ENNReal.ofReal (Real.exp (-θ*r))*optimalActionMGF θ^t := by
    unfold outerRightBarrier
    exact iInf_le_of_le θ (iInf_le_of_le hθN (iInf_le_of_le hθ le_rfl))
  have hMpow := pow_le_pow_left' hM t
  have h1 : ENNReal.ofReal (Real.exp (-θ*r))*optimalActionMGF θ^t ≤
      A*ENNReal.ofReal (Real.exp ((t:ℝ)*D)) := by
    have H : ENNReal.ofReal (Real.exp (-θ*r))*optimalActionMGF θ^t ≤
        ENNReal.ofReal (Real.exp (-θ*r))*(actionMGF a θ*ENNReal.ofReal (Real.exp D))^t := by gcongr
    refine H.trans_eq ?_
    rw [mul_pow,← ENNReal.ofReal_pow (Real.exp_nonneg D),← Real.exp_nat_mul]
    unfold A weightExp
    ac_rfl
  have hV : ENNReal.ofReal (R40_prefactor/(t:ℝ))≤V :=
    (ENNReal.ofReal_le_ofReal hPref).trans ENNReal.ofReal_toReal_le
  have hE := Real.exp_le_exp.mpr hPhase
  rw [Real.exp_add,Real.exp_log (div_pos ht0 R40_prefactor_pos)] at hE
  have hRe : Real.exp ((t:ℝ)*D)≤(R40_prefactor/(t:ℝ))*Real.exp W := by
    have H := mul_le_mul_of_nonneg_left hE (show 0≤R40_prefactor/(t:ℝ) by positivity [R40_prefactor_pos])
    have e : R40_prefactor/(t:ℝ)*(Real.exp ((t:ℝ)*D)*((t:ℝ)/R40_prefactor))=
        Real.exp ((t:ℝ)*D) := by field_simp [ht0.ne',R40_prefactor_pos.ne']
    rwa [e] at H
  have hP : ENNReal.ofReal (Real.exp ((t:ℝ)*D))≤V*weightExp W := by
    refine (ENNReal.ofReal_le_ofReal hRe).trans ?_
    rw [ENNReal.ofReal_mul (by positivity [R40_prefactor_pos])]
    unfold weightExp
    gcongr
  have hmul : A*ENNReal.ofReal (Real.exp ((t:ℝ)*D))≤A*(V*weightExp W) := by gcongr
  have H := (hOpt.trans h1).trans hmul
  unfold R43_innerPayoff R41_expPhasePayoff
  rw [href,mul_assoc]
  exact H.trans (le_add_right le_rfl)

#print axioms R40_clip_compare_at_tilt
end StrongMaximalEndpoint
