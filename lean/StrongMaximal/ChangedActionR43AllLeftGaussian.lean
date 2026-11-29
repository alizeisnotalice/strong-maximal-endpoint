import StrongMaximal.ChangedActionR43AllLeftAuxEnvelope
import StrongMaximal.ChangedActionR36SignedSaddleCalibration

namespace StrongMaximalEndpoint
open Set
open scoped ENNReal

/-- Uniform negative saddle rate: the variance floor is integrated on the
whole signed interval, not approximated at a single endpoint. -/
theorem R43_negative_saddle_log_rate (a q : ℝ) (hq : 0≤q) (hq' : q≤1/12) :
    actionLogMGF a (-q)+q*saddleMean a (-q)≤ -q^2/4 := by
  let F := fun θ => actionLogMGF a θ-θ*saddleMean a θ+θ^2/4
  have hD (θ : ℝ) (hθ : θ<1) :
      HasDerivAt F (θ*(1/2-tiltedVariance a θ)) θ := by
    have H := ((saddleMean_hasDerivAt a θ hθ).sub
      ((hasDerivAt_id θ).mul (R41_saddleMean_hasDerivAt_variance a θ hθ))).add
      (((hasDerivAt_id θ).pow 2).div_const 4)
    convert H using 1
    · rfl
    · simp only [id_eq]; ring
  have hm : MonotoneOn F (Icc (-q) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro θ hθ
      exact (hD θ (hθ.2.trans_lt zero_lt_one)).continuousAt.continuousWithinAt
    · intro θ hθ
      exact (hD θ ((interior_subset hθ).2.trans_lt zero_lt_one)).differentiableAt.differentiableWithinAt
    · intro θ hθ
      have hI := interior_subset hθ
      rw [(hD θ (hI.2.trans_lt zero_lt_one)).deriv]
      have hV := R36_signed_saddle_variance_half a θ (abs_le.mpr
        ⟨by linarith only [hI.1,hq'],by linarith only [hI.2]⟩)
      exact mul_nonneg_of_nonpos_of_nonpos hI.2 (sub_nonpos.mpr hV)
  have hF : F 0=0 := by
    unfold F
    rw [actionLogMGF_split a 0 (by norm_num)]
    simp
  have H := hm ⟨le_rfl,neg_nonpos.mpr hq⟩ ⟨neg_nonpos.mpr hq,le_rfl⟩ (neg_nonpos.mpr hq)
  rw [hF] at H
  unfold F at H
  linarith only [H]

set_option maxHeartbeats 4700000 in
theorem R43_actual_current_density_gaussian (a q : ℝ) (n : ℕ)
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    |R41_referenceDensity a t r|≤
      (32*R41_densityConst 0/Real.sqrt T)*Real.exp (-T*q^2/4) := by
  intro t T r
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let G := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hθ : -q<1 := by linarith only [hq]
  have hf := R36_actual_density_shift_signed a (-q) (k:=n+15) (by omega) hθ (0:ℝ)
  change R41_referenceDensity a t (r-0)=
    (actionMGF a (-q)^t*weightExp (-(-q)*r)).toReal*Real.exp ((-q)*0)*g (-0) at hf
  simp only [sub_zero,neg_neg,mul_zero,Real.exp_zero,mul_one,neg_zero] at hf
  change R41_referenceDensity a t r=G*g 0 at hf
  have hG : G≤Real.exp (-T*q^2/4) := by
    unfold G
    rw [show q*r= -(-q)*r by ring, R36_action_likelihood_exponential a (-q) r t hθ]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (R43_negative_saddle_log_rate a q hq.le hq') (show 0≤T by positivity)
    unfold r T at *
    nlinarith only [h]
  have hg := (R43_signed_spatial_density_jets a q n hq.le hq' hscaled).2 0 (by decide) 0
  have hg' : |g 0|≤32*R41_densityConst 0/Real.sqrt T := by
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using hg
  rw [hf,abs_mul,abs_of_nonneg (show 0≤G from ENNReal.toReal_nonneg), mul_comm]
  exact mul_le_mul hg' hG ENNReal.toReal_nonneg (by unfold R41_densityConst; positivity [Real.pi_pos])

/-- A purely algebraic version of the useful Gaussian-to-polynomial
corollary on the logarithmic moderate-deviation band. -/
theorem R43_early_gaussian_to_power (T q : ℝ) (hT : 1≤T) (hQ : 32*Real.log T≤T*q^2) :
    Real.exp (-T*q^2/4)≤ 1/T^8 := by
  have hTp : 0<T := by linarith only [hT]
  calc
    _ ≤ Real.exp (-(8*Real.log T)) := Real.exp_le_exp.mpr (by linarith only [hQ])
    _ = _ := by rw [Real.exp_neg,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log hTp,one_div]

#print axioms R43_negative_saddle_log_rate
#print axioms R43_actual_current_density_gaussian
#print axioms R43_early_gaussian_to_power
end StrongMaximalEndpoint
