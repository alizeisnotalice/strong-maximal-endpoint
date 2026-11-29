import StrongMaximal.ChangedActionR43MatchedCoefficientSlack
import StrongMaximal.ChangedActionR43ContactSaddlePhase

namespace StrongMaximalEndpoint

theorem R43_phase_squared_bounds_numeric (u v e : ℝ)
    (hv : 0<v) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : |u/v+1| ≤ e) :
    (1-e)^2*v^2 ≤ u^2 ∧ u^2 ≤ (1+e)^2*v^2 := by
  have hA : (1-e)*v ≤ |u| := by
    have H := (le_div_iff₀ hv).1 (show 1-e ≤ -u/v by
      rw [neg_div]; linarith only [(abs_le.mp h).2])
    exact H.trans (neg_le_abs _)
  have hB : |u| ≤ (1+e)*v := by
    have h' : |u/v| ≤ 1+e := by
      have HH := (abs_le.mp h).1
      have HH' := (abs_le.mp h).2
      exact abs_le.mpr ⟨by linarith only [HH],by linarith only [HH']⟩
    rw [abs_div,abs_of_pos hv] at h'
    exact (div_le_iff₀ hv).1 h'
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (1-e)*v by positivity [sub_nonneg.mpr he']) hA 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [mul_pow,sq_abs] at h₁
  rw [mul_pow,sq_abs] at h₂
  exact ⟨h₁,h₂⟩

/-- The exact reference-action source has the sharp lower phase coefficient.
The signed tilt error and the monotone clock contribution are separate. -/
theorem R43_actual_signed_phase_source_floor
    (a q ℓ α d : ℝ) (s : ℕ→ℝ) (t : ℕ)
    (ha : 0 ≤ a) (ha' : |a| ≤ 3) (hα : 0 ≤ α) (hq : 0<q) (hq' : q ≤ 1/12)
    (hd : 0 ≤ d) (hT : 2 ≤ t) (hClock : s t ≤ s (t+1))
    (hNear : |actionMean a-ℓ| ≤ d*q) (hSmall : 4*(86*q+d) ≤ 1) :
    let ν := tiltedVariance a (-q)
    let R := ((t+1:ℕ):ℝ)*saddleMean a (-q)
    let f := R41_referenceDensity a (t+1) R
    let e := 4*(86*q+d)
    α*(actionP a*ν^2/8)*(1-e)^2*(f*q^2) ≤ R41_poissonSource a ℓ α s t R := by
  intro ν R f e
  have hv : 0<ν := tiltedVariance_pos a (-q) (by linarith only [hq])
  have hF : 0 ≤ f := (R41_referenceDensity_bounds ha (t+1) R).1
  have H := R43_contact_phase_geometry a q ℓ d ha' hq hq' hd hNear
  have H' := (R43_phase_squared_bounds_numeric (saddleMean a (-q)-ℓ) (ν*q) e
    (by positivity) (by unfold e; positivity) hSmall H).1
  rw [R36_exact_source a ℓ α ha s t hT R]
  have hT' : 0<((t+1:ℕ):ℝ) := by positivity
  have he : R/((t+1:ℕ):ℝ)=saddleMean a (-q) := by unfold R; field_simp
  rw [he]
  have hT₁ := mul_le_mul_of_nonneg_left H' (show 0 ≤ α*(actionP a/8)*f by positivity [actionP_pos a])
  have hT₂ := mul_nonneg (sub_nonneg.mpr hClock) hF
  nlinarith only [hT₁,hT₂]

#print axioms R43_phase_squared_bounds_numeric
#print axioms R43_actual_signed_phase_source_floor
end StrongMaximalEndpoint
