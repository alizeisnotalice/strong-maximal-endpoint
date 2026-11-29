import StrongMaximal.ChangedActionR43MatchedCoefficientSlack

namespace StrongMaximalEndpoint

/-- Choose one positive slack parameter before taking the large-time
threshold. This retains the factor α−1 from the physical source. -/
theorem R43_strict_phase_spend_slack (A α : ℝ) (hA : 0<A) (hα : 1<α) :
    ∃ h : ℝ, 0<h ∧ h<1/8 ∧ h<A ∧
      (A+h)*(1+h)/(1-h)*((1+2*h)^2/(1-2*h))*(1+12*h)+
        2*h*(1+h)/(1-h)+h < α*(A-h)*(1-h)^2 := by
  let F := fun h : ℝ => α*(A-h)*(1-h)^2-
      ((A+h)*(1+h)/(1-h)*((1+2*h)^2/(1-2*h))*(1+12*h)+2*h*(1+h)/(1-h)+h)
  have ca (p q : ℝ) : Continuous (fun h : ℝ => p+q*h) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have cm (p q : ℝ) : Continuous (fun h : ℝ => p-q*h) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have cm₀ (p : ℝ) : Continuous (fun h : ℝ => p-h) := continuous_const.sub continuous_id
  have hF : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.sub
    · exact ((continuous_const.mul (cm₀ A)).mul ((cm₀ 1).pow 2)).continuousAt
    · have h₁ : ContinuousAt (fun h : ℝ => (A+h)*(1+h)/(1-h)) 0 :=
        ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)).continuousAt.div
          (cm₀ 1).continuousAt (by change (1:ℝ)-0≠0; norm_num)
      have h₂ : ContinuousAt (fun h : ℝ => (1+2*h)^2/(1-2*h)) 0 :=
        ((ca 1 2).pow 2).continuousAt.div (cm 1 2).continuousAt (by change (1:ℝ)-2*0≠0; norm_num)
      have h₃ : ContinuousAt (fun h : ℝ => 2*h*(1+h)/(1-h)) 0 :=
        ((continuous_const.mul continuous_id).mul (continuous_const.add continuous_id)).continuousAt.div
          (cm₀ 1).continuousAt (by change (1:ℝ)-0≠0; norm_num)
      exact ((((h₁.mul h₂).mul (ca 1 12).continuousAt).add h₃).add continuousAt_id)
  have hF₀ : 0<F 0 := by
    have H := mul_pos (sub_pos.mpr hα) hA
    unfold F
    norm_num
    nlinarith only [H]
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp hF (F 0) hF₀
  let h := min (min (r/2) (1/16)) (A/2)
  have h₀ : 0<h := by unfold h; positivity
  have hr' : h<r := by
    unfold h
    have H₁ := min_le_left (min (r/2) (1/16)) (A/2)
    have H₂ := min_le_left (r/2) (1/16:ℝ)
    linarith only [H₁,H₂,hr]
  have h₁ : h<1/8 := by
    unfold h
    have H₁ := min_le_left (min (r/2) (1/16)) (A/2)
    have H₂ := min_le_right (r/2) (1/16:ℝ)
    linarith only [H₁,H₂]
  have h₂ : h<A := by
    unfold h
    have H₁ := min_le_right (min (r/2) (1/16)) (A/2)
    linarith only [H₁,hA]
  have H' := H (show dist h 0<r by rw [Real.dist_eq,sub_zero,abs_of_pos h₀]; exact hr')
  rw [Real.dist_eq] at H'
  have H'' : 0<F h := by linarith only [(abs_lt.mp H').1]
  exact ⟨h,h₀,h₁,h₂,sub_pos.mp H''⟩

#print axioms R43_strict_phase_spend_slack
end StrongMaximalEndpoint
