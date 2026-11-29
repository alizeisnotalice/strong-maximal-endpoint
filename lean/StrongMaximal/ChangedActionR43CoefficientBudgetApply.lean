import StrongMaximal.ChangedActionR43CoefficientBudgetStrict
import StrongMaximal.ChangedActionR43SourcePhaseLower

namespace StrongMaximalEndpoint

theorem R43_signed_phase_coefficient_slack (μ ε : ℝ) (hμ : μ=1+Real.exp (-μ)) (hε : 0<ε) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ a q : ℝ, |a| ≤ 3 → |(1+q)*a| ≤ 3 → 0 ≤ q → q ≤ 1/12 →
      |a-μ| ≤ ρ → q ≤ ρ →
      |actionP a*(tiltedVariance a (-q))^2/8-actionP μ*μ^2/8| ≤ ε := by
  let F := fun a : ℝ => actionP a*(tiltedVariance a 0)^2/8
  have hP : Continuous actionP := Differentiable.continuous
    (fun a => (R41_actionP_deriv_action a).differentiableAt)
  have hV : Continuous (fun a => tiltedVariance a 0) := Differentiable.continuous
    (fun a => (R41_zeroTiltVariance_action_deriv a).differentiableAt)
  have hF : Continuous F := (hP.mul (hV.pow 2)).div_const 8
  have hFμ : F μ=actionP μ*μ^2/8 := by unfold F; rw [(R41_zeroTilt_optimal_coefficients μ hμ).2.1]
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε/2) (by positivity)
  let ρ := min (r/2) (ε/216)
  have hρ : 0<ρ := by unfold ρ; positivity
  have hR : ρ<r := (min_le_left _ _).trans_lt (by linarith only [hr])
  refine ⟨ρ,hρ,?_⟩
  intro a q ha hsc hq hq' haμ hqρ
  have hFa := H (show dist a μ<r by rw [Real.dist_eq]; exact haμ.trans_lt hR)
  rw [Real.dist_eq,hFμ] at hFa
  let u := tiltedVariance a (-q)
  let v := tiltedVariance a 0
  have hu : 0 ≤ u := (tiltedVariance_pos a _ (by linarith only [hq])).le
  have hv : 0 ≤ v := (tiltedVariance_pos a _ (by norm_num : (0:ℝ)<1)).le
  have hu' : u ≤ 10 := R43_negative_saddle_variance_ceiling a q hq hsc
  have hv' : v ≤ 10 := by
    have h := R43_negative_saddle_variance_ceiling a 0 le_rfl (by simpa only [mul_zero,add_zero,one_mul] using ha)
    simpa only [neg_zero] using h
  have hDiff : |u-v| ≤ 43*q := R43_negative_saddle_variance_lipschitz a q ha hq hq'
  have hSq : |u^2-v^2| ≤ 860*q := by
    rw [show u^2-v^2=(u-v)*(u+v) by ring,abs_mul,abs_of_nonneg (add_nonneg hu hv)]
    exact (mul_le_mul hDiff (show u+v ≤ 20 by linarith only [hu',hv']) (add_nonneg hu hv) (by positivity)).trans_eq
      (by ring)
  have hChange : |actionP a*u^2/8-F a| ≤ 108*q := by
    have e : actionP a*u^2/8-F a=(actionP a*(u^2-v^2))/8 := by unfold F v; ring
    rw [e,abs_div,abs_mul,abs_of_pos (actionP_pos a),abs_of_pos (by norm_num : (0:ℝ)<8)]
    have H' := mul_le_mul (actionP_le_one a) hSq (abs_nonneg _) (by norm_num)
    linarith only [H',hq]
  have hqSmall : 108*q ≤ ε/2 := by
    have H := hqρ.trans (min_le_right _ _)
    linarith only [H]
  have he : actionP a*u^2/8-actionP μ*μ^2/8=
      (actionP a*u^2/8-F a)+(F a-actionP μ*μ^2/8) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [hChange,hqSmall,hFa.le])

#print axioms R43_signed_phase_coefficient_slack

set_option maxHeartbeats 8300000 in
/-- Plug the actual small errors into the strict one-parameter budget. -/
theorem R43_strict_phase_spend_monotone
    (A α h σ d e p Gsrc Gloss err rem phase : ℝ)
    (hA : 0<A) (hα : 0 ≤ α) (hh : 0<h) (hh₀ : h < 1/8) (hhA : h<A)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ h)
    (he : 0 ≤ e) (he' : e ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hG : 0 ≤ Gloss) (hGl : Gloss ≤ A+h) (hGs : A-h ≤ Gsrc)
    (hErr : 0 ≤ err) (hErr' : err ≤ h) (hRem : rem ≤ h)
    (hPhase : 0 ≤ phase) (hPhase' : phase ≤ h)
    (hSpend : (A+h)*(1+h)/(1-h)*((1+2*h)^2/(1-2*h))*(1+12*h)+
        2*h*(1+h)/(1-h)+h ≤ α*(A-h)*(1-h)^2) :
    Gloss*(1+h)/(1-h)*(((1+2*e)^2/(1-2*e))*(σ+12*d))+
      2*p*(1+1/h)*err^2/(1-h)+rem ≤ α*Gsrc*(1-phase)^2 := by
  have hh₁ : 0<1-h := by linarith only [hh₀]
  have hh₂ : 0<1-2*h := by linarith only [hh₀]
  have he₂ : 0<1-2*e := by linarith only [he',hh₀]
  have hNum : (1+2*e)^2 ≤ (1+2*h)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [he']) 2
  have hRat : (1+2*e)^2/(1-2*e) ≤ (1+2*h)^2/(1-2*h) :=
    (div_le_div_of_nonneg_right hNum he₂.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh₂ (by linarith only [he']))
  have hSd : σ+12*d ≤ 1+12*h := by linarith only [hs',hd']
  have hZ : ((1+2*e)^2/(1-2*e))*(σ+12*d) ≤ ((1+2*h)^2/(1-2*h))*(1+12*h) :=
    mul_le_mul hRat hSd (by positivity) (by positivity)
  have hA' : Gloss*(1+h)/(1-h) ≤ (A+h)*(1+h)/(1-h) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGl (by positivity)) hh₁.le
  have H₁ := mul_le_mul hA' hZ (show 0 ≤ ((1+2*e)^2/(1-2*e))*(σ+12*d) by positivity)
    (show 0 ≤ (A+h)*(1+h)/(1-h) by positivity)
  have hErr₂ : err^2 ≤ h^2 := pow_le_pow_left₀ hErr hErr' 2
  have H₂ : 2*p*(1+1/h)*err^2/(1-h) ≤ 2*h*(1+h)/(1-h) := by
    have H := mul_le_mul hp' hErr₂ (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ 2*(1+1/h) by positivity)
    have H'' := div_le_div_of_nonneg_right H' hh₁.le
    refine (le_of_eq ?_).trans (H''.trans_eq ?_)
    · ring
    · field_simp [hh.ne',hh₁.ne'] <;> ring
  have H₃ : α*(A-h)*(1-h)^2 ≤ α*Gsrc*(1-phase)^2 := by
    have hP : (1-h)^2 ≤ (1-phase)^2 :=
      pow_le_pow_left₀ hh₁.le (by linarith only [hPhase']) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hGs hα) hP (sq_nonneg _)
      (mul_nonneg hα ((sub_pos.mpr hhA).le.trans hGs))
  have H' := add_le_add (add_le_add H₁ H₂) hRem
  have eq : ((A+h)*(1+h)/(1-h))*(((1+2*h)^2/(1-2*h))*(1+12*h))+
      2*h*(1+h)/(1-h)+h=
      (A+h)*(1+h)/(1-h)*((1+2*h)^2/(1-2*h))*(1+12*h)+2*h*(1+h)/(1-h)+h := by ring
  exact H'.trans (eq.le.trans (hSpend.trans H₃))

#print axioms R43_strict_phase_spend_monotone

end StrongMaximalEndpoint
