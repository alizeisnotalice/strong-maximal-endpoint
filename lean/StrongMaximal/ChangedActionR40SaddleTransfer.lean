import StrongMaximal.ChangedActionR40ClipComplete
import StrongMaximal.ActionTiltClosed

namespace StrongMaximalEndpoint
open Set

theorem R40_saddle_action_lipschitz (a μ θ : ℝ) (hμ : 0≤μ) (hμ2 : μ≤2)
    (hθ0 : 0≤θ) (hθ1 : θ≤1) (hA : |a-μ|≤1) :
    |saddleMean a θ-saddleMean μ θ|≤5*|a-μ| := by
  have hR : 0≤1-θ := sub_nonneg.mpr hθ1
  have hDiff : |(1-θ)*a-(1-θ)*μ|≤ |a-μ| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hR]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hP := actionP_local_lipschitz (hDiff.trans hA)
  have hD : |tiltedActionP a θ-tiltedActionP μ θ|≤2*|a-μ| := by
    rw [tiltedActionP_closed a θ,tiltedActionP_closed μ θ]
    exact hP.trans (mul_le_mul_of_nonneg_left hDiff (by norm_num))
  unfold saddleMean
  rw [show (1-θ)⁻¹+a*tiltedActionP a θ-((1-θ)⁻¹+μ*tiltedActionP μ θ)=
      (a-μ)*tiltedActionP a θ+μ*(tiltedActionP a θ-tiltedActionP μ θ) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hμ,abs_of_nonneg (tiltedActionP_nonneg a θ)]
  have hA' := mul_le_mul_of_nonneg_left (tiltedActionP_le_one a θ) (abs_nonneg (a-μ))
  have hB' := mul_le_mul_of_nonneg_left hD hμ
  have hC := mul_le_mul_of_nonneg_right hμ2 (abs_nonneg (a-μ))
  nlinarith only [hA',hB',hC]

/-- The paper clips in the fixed μ saddle coordinate. An actual matched
a-saddle lies in a uniformly enlarged compact positive tilt interval
at every slope in the interface. -/
theorem R40_fixed_slope_saddle_transfer (a μ ρ y : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha0 : 0≤a) (ha2 : a≤μ)
    (hρ : 0<ρ) (hρ1 : 3*ρ≤1/12) (hA : |a-μ|≤ρ/10)
    (hlo : saddleMean μ ρ≤y) (hhi : y≤ saddleMean μ (2*ρ)) :
    ∃ θ∈Icc (ρ/2) (3*ρ), saddleMean a θ=y := by
  have hm : 0<μ := by linarith [Real.exp_pos (-μ)]
  have hm2 : μ≤2 := by
    have E := Real.exp_le_exp.mpr (neg_nonpos.mpr hm.le)
    rw [Real.exp_zero] at E
    linarith
  have hm3 : |μ|≤3 := by rw [abs_of_pos hm]; linarith
  have hA1 : |a-μ|≤1 := hA.trans (by linarith)
  have H₁ := R40_saddle_action_lipschitz a μ (ρ/2) hm.le hm2 (by positivity) (by linarith) hA1
  have H₂ := R40_saddle_action_lipschitz a μ (3*ρ) hm.le hm2 (by positivity) (by linarith) hA1
  have W₁ := (R41_saddleMean_window μ (ρ/2) ρ hm3 (by positivity) (by linarith) (by linarith)).1
  have W₂ := (R41_saddleMean_window μ (2*ρ) (3*ρ) hm3 (by positivity) (by linarith) hρ1).1
  have hLo : saddleMean a (ρ/2)≤y := by linarith only [(abs_le.mp H₁).2,W₁,hA,hlo]
  have hHi : y≤ saddleMean a (3*ρ) := by linarith only [(abs_le.mp H₂).1,W₂,hA,hhi,hρ]
  have hC : ContinuousOn (saddleMean a) (Icc (ρ/2) (3*ρ)) := by
    intro θ hθ
    exact (R41_saddleMean_hasDerivAt_variance a θ (by linarith [hθ.2])).continuousAt.continuousWithinAt
  have HH := intermediate_value_Icc (show ρ/2≤3*ρ by linarith) hC
  exact HH ⟨hLo,hHi⟩

#print axioms R40_saddle_action_lipschitz
#print axioms R40_fixed_slope_saddle_transfer
end StrongMaximalEndpoint
