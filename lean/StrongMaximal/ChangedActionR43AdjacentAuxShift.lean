import StrongMaximal.ChangedActionR43AdjacentActualDeficit

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

/-- Unlike the base circulation estimate, an auxiliary density needs only
its uniformly bounded first derivative for this adjacent-layer bound. -/
theorem R43_lipschitz_expectation_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g X : ℝ→ℝ) (L x m : ℝ) (hL : 0≤ L)
    (hg : Differentiable ℝ g) (hD : ∀ u, |deriv g u|≤ L)
    (hI : Integrable (fun z => g (X z)) μ) (hX : Integrable (fun z => |X z|) μ)
    (hM : (∫ z,|X z| ∂μ)≤ m) :
    |g x-(∫ z,g (X z) ∂μ)|≤ L*(|x|+m) := by
  let H := fun z : ℝ => L*(|x|+ |X z|)
  let F := fun z : ℝ => g x-g (X z)
  have hF : Integrable F μ := (integrable_const _).sub hI
  have hH : Integrable H μ := ((integrable_const _).add hX).const_mul L
  have he : (∫ z,F z ∂μ)=g x-(∫ z,g (X z) ∂μ) := by
    unfold F
    rw [integral_sub (integrable_const _) hI,integral_const,probReal_univ,one_smul]
  rw [← he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF.norm hH ?_).trans ?_)
  · filter_upwards with z
    have h := (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hg u) (fun u _ => by rw [Real.norm_eq_abs]; exact hD u) (mem_univ (X z)) (mem_univ x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hL)
  unfold H
  rw [integral_const_mul,integral_add (f:=fun _ : ℝ => |x|) (integrable_const _) hX,
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) hL

set_option maxHeartbeats 4500000 in
theorem R43_actual_adjacent_auxiliary_shift :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q b x : ℝ) (n t : ℕ),
      0< n → 0≤ q → q≤1/12 → |(1+q)*a|≤3 →
      |R41_auxPhysicalDensity a (-q) (n+15) (n+14) t b x-
        R41_auxPhysicalDensity a (-q) (n+16) (n+15) (t+1) b 0|≤(C/(n:ℝ))*(|x|+11) := by
  obtain ⟨C₀,hC₀,HC₀⟩ := R36_aux_signed_value_le
  obtain ⟨C₁,hC₁,HC₁⟩ := R36_aux_signed_deriv_le
  refine ⟨4*C₁,by positivity,?_⟩
  intro a q b x n t hn hq hq' ha
  let θ := -q
  let μ := tiltedIncrement a θ
  let X := fun z => saddleMean a θ-z
  let g := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
  let G := R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) b
  let K := (1-θ)*C₀/Real.sqrt (n:ℝ)
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  have ha' : |(1-θ)*a|≤3 := by unfold θ; rwa [sub_neg_eq_add]
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hg : Continuous g := R41_auxPhysicalDensity_continuous a θ _ _ _ _
  have hI : Integrable (fun z => g (X z)) μ := by
    apply Integrable.of_bound ((hg.comp (by unfold X; fun_prop)).aestronglyMeasurable) K
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact HC₀ a θ b (X z) n t ha' hθ hn
  have hgD (u : ℝ) : DifferentiableAt ℝ g u ∧ |deriv g u|≤4*C₁/(n:ℝ) := by
    obtain ⟨h,H⟩ := HC₁ a θ b u n t ha' hθ hn
    refine ⟨h,H.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hθ₂ : (1-θ)^2≤(2:ℝ)^2 := pow_le_pow_left₀ (sub_pos.mpr hθ).le (by unfold θ; linarith only [hq']) _
    have h := mul_le_mul_of_nonneg_right hθ₂ hC₁
    linarith only [h]
  obtain ⟨hX,_,hm,_⟩ := R43_signed_increment_shift_moments a q hq ha
  have h := R43_lipschitz_expectation_shift μ g X (4*C₁/(n:ℝ)) x 11 (by positivity)
    (fun u => (hgD u).1) (fun u => (hgD u).2) hI hX hm
  have e := R43_actual_auxiliary_density_succ a θ b n t hn ha' hθ 0
  change G 0=∫ z,g (0+X z) ∂μ at e
  simp only [zero_add] at e
  rw [← e] at h
  exact h

#print axioms R43_lipschitz_expectation_shift
#print axioms R43_actual_adjacent_auxiliary_shift
end StrongMaximalEndpoint
