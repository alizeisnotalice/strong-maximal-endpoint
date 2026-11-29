import StrongMaximal.ChangedActionR44NormalizedReferencePayoff
import StrongMaximal.ChangedActionR44EndpointExponential
import StrongMaximal.ChangedActionR44PoissonShiftLimit
open scoped ENNReal Topology

namespace StrongMaximalEndpoint
open Filter

set_option maxHeartbeats 8500000 in
/-- Complete asymptotic of the upper barrier at the genuine moving
threshold, including its original clock and additive finite floor. -/
theorem R44_actual_inner_log_coefficient (a q : ℕ→ℝ) (μ α C Λ u : ℝ)
    (s : ℕ→ℝ) (t₀ : ℕ) (hμ : μ=1+Real.exp (-μ)) (hΛ : 0≤Λ)
    (hs : ∀ n : ℕ, 0 ≤ s n ∧ s n ≤ 1)
    (ha : Tendsto a atTop (𝓝 μ)) (hq : Tendsto q atTop (𝓝 0))
    (hProf : ∀ᶠ n : ℕ in atTop, R44SelectedMatchedData μ α C Λ s t₀ (n+18) (a n) (q n)) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let b := actionMean (a n)-a n
      let r := (t:ℝ)*matchedEll (a n)+u
      ((R43_innerPayoff (a n) (matchedEll (a n)) α (Λ*b^2/(t:ℝ)) s t t r).toReal-1)/
        (R44_baseGaussianDensity μ t*Real.log (t:ℝ)))
      atTop (𝓝 ((9-μ)/24-C+α*((μ-1)/8))) := by
  let T (n : ℕ) : ℕ := n+18
  let ell (n : ℕ) := matchedEll (a n)
  let b (n : ℕ) := actionMean (a n)-a n
  let r (n : ℕ) := (T n:ℝ)*ell n+u
  let L (n : ℕ) := Real.log (T n:ℝ)
  let B (n : ℕ) := R44_baseGaussianDensity μ (T n)
  let A (n : ℕ) := B n*L n
  let f (n : ℕ) := R41_referenceDensity (a n) (T n) (r n)
  let J (n : ℕ) := R41_poisson (a n) (ell n) (T n) (r n)
  let v (n : ℕ) := (referencePayoff (a n) (T n) (T n) (r n)).toReal
  let U (n : ℕ) := α*J n+s (T n)*f n
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₃ : μ≤3 := by
    have H := Real.exp_le_one_iff.mpr (by linarith only [hm] : -μ≤0)
    linarith only [H,hμ]
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat 18
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)
  have hI : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hA : Tendsto A atTop (𝓝 0) := (R44_endpoint_scale_tendsto_zero hm).comp hT
  have hTPos (n : ℕ) : 0<T n := by unfold T; omega
  have hTP (n : ℕ) : 0<(T n:ℝ) := by unfold T; positivity
  have hBP (n : ℕ) : 0<B n := R44_baseGaussianDensity_pos hm (hTPos n)
  have hLP (n : ℕ) : 0<L n := Real.log_pos (by exact_mod_cast (show 1<T n by unfold T; omega))
  have hAP (n : ℕ) : 0<A n := mul_pos (hBP n) (hLP n)
  have hGate : ∀ᶠ n : ℕ in atTop, |a n| ≤ 3 ∧ a n ≤ μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (n+18) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (n+18) := by
    filter_upwards [hProf] with n hn
    have A : 0≤a n := zero_le_one.trans hn.one_le_action
    exact ⟨by rw [abs_of_nonneg A]; exact hn.action_le_mu.trans hμ₃,
      hn.action_le_mu,hn.close_action,hn.exact_match⟩
  have hTilt : ∀ᶠ n : ℕ in atTop, 0≤a n ∧ a n≤3 ∧ 0 < q n ∧ q n≤1/12 ∧ |(1+q n)*a n|≤3 := by
    filter_upwards [hProf] with n hn
    exact ⟨zero_le_one.trans hn.one_le_action,hn.action_le_mu.trans hμ₃,hn.positive_tilt_size,
      hn.small_tilt_size,hn.product_gate⟩
  have hf : Tendsto (fun n => f n/B n) atTop (𝓝 1) :=
    R44_actual_density_gaussian_scale a μ C u hμ ha hGate
  have hV : Tendsto (fun n => (v n-1)/A n) atTop (𝓝 ((9-μ)/24-C)) :=
    R44_actual_reference_payoff_log_coefficient a q μ α C Λ u s t₀ hμ ha hProf
  have hJ : Tendsto (fun n => J n/(f n*L n)) atTop (𝓝 ((μ-1)/8)) := by
    have H := R44_poisson_limit_at_fixed_shifts a q μ u hμ ha hq hTilt
    apply H.congr'
    filter_upwards [hProf] with n hn
    change R41_poisson (a n) (saddleMean (a n) (-q n)) (T n)
      ((T n:ℝ)*saddleMean (a n) (-q n)+u)/
        (R41_referenceDensity (a n) (T n) ((T n:ℝ)*saddleMean (a n) (-q n)+u)*L n)=_
    rw [← hn.saddle]
  have hJ' : Tendsto (fun n => J n/A n) atTop (𝓝 ((μ-1)/8)) := by
    have H := hJ.mul hf
    rw [mul_one] at H
    apply H.congr'
    filter_upwards [hf.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n h
    have hp : 0<f n := (div_pos_iff_of_pos_right (hBP n)).1 h
    change J n/(f n*L n)*(f n/B n)=J n/A n
    unfold A
    field_simp [hp.ne',(hBP n).ne',(hLP n).ne']
  have hS : Tendsto (fun n => (s (T n)*f n)/A n) atTop (𝓝 0) := by
    have H := hf.mul hI
    rw [mul_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards [hProf] with n h
      have hf := (R41_referenceDensity_bounds (zero_le_one.trans h.one_le_action) (T n) (r n)).1
      change 0≤(s (T n)*f n)/A n
      exact div_nonneg (mul_nonneg (hs _).1 hf) (hAP n).le
    · filter_upwards [hProf] with n h
      have hf := (R41_referenceDensity_bounds (zero_le_one.trans h.one_le_action) (T n) (r n)).1
      refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left hf (hs _).2) (hAP n).le).trans_eq ?_
      unfold A
      ring
  have hU : Tendsto (fun n => U n/A n) atTop (𝓝 (α*((μ-1)/8))) := by
    have H := (hJ'.const_mul α).add hS
    rw [add_zero] at H
    apply H.congr'
    exact Eventually.of_forall (fun n => by unfold U; ring)
  have hF : Tendsto (fun n => (Λ*(b n)^2)/A n) atTop (𝓝 0) := by
    have J := ((R44_baseGaussianDensity_ratio hm).comp hT).inv₀ (one_ne_zero : (1:ℝ)≠0)
    rw [inv_one] at J
    have H := (J.mul hI).const_mul (Λ*μ)
    simp only [mul_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards with n
      exact div_nonneg (mul_nonneg hΛ (sq_nonneg _)) (hAP n).le
    · filter_upwards [hProf] with n h
      have HH : (b n)^2≤μ*L n/(T n:ℝ) := h.drift_budget
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HH hΛ) (hAP n).le).trans_eq ?_
      change Λ*(μ*L n/(T n:ℝ))/A n=(Λ*μ)*((B n/R44_logScale (T n))⁻¹*(L n)⁻¹)
      unfold A R44_logScale
      change _=(Λ*μ)*((B n/(L n/(T n:ℝ)))⁻¹*(L n)⁻¹)
      field_simp [(hBP n).ne',(hLP n).ne',(hTP n).ne']
      <;> ring
  have H := (R44_exponentiated_reference_scale v U A ((9-μ)/24-C) (α*((μ-1)/8))
    hA (Eventually.of_forall hAP) hV hU).add hF
  rw [add_zero] at H
  apply H.congr'
  apply Eventually.of_forall
  intro n
  let I := R43_innerPayoff (a n) (ell n) α (Λ*(b n)^2/(T n:ℝ)) s (T n) (T n) (r n)
  have hφ : (referencePayoff (a n) (T n) (T n) (r n)) ≠ ⊤ :=
    (R36_reference_toReal_finite (a n) (hTPos n) (T n) (r n)).2
  have hE : R41_expPhasePayoff (a n) (ell n) α s (T n) (T n) (r n) ≠ ⊤ := by
    unfold R41_expPhasePayoff
    exact ENNReal.mul_ne_top hφ (weightExp_ne_top _)
  have ee : I.toReal=v n*Real.exp (U n/v n)+Λ*(b n)^2 := by
    unfold I R43_innerPayoff
    rw [ENNReal.toReal_add hE ENNReal.ofReal_ne_top, R36_expPhasePayoff_toReal,
      ENNReal.toReal_ofReal (by positivity),show Λ*(b n)^2/(T n:ℝ)*(T n:ℝ)=Λ*(b n)^2 from
        div_mul_cancel₀ _ (hTP n).ne']
    rfl
  change (v n*Real.exp (U n/v n)-1)/A n+Λ*(b n)^2/A n=(I.toReal-1)/A n
  rw [ee]
  ring

#print axioms R44_actual_inner_log_coefficient
end StrongMaximalEndpoint
