import StrongMaximal.ChangedActionR43EarlyMillsPhysical
import StrongMaximal.ChangedActionR36ExpJet

namespace StrongMaximalEndpoint

theorem R43_exp_remainder_bound {v U : ℝ} (hv : 0<v) (hU : 0≤U) :
    0≤v*Real.exp (U/v)-v-U ∧
      v*Real.exp (U/v)-v-U≤U^2*Real.exp (U/v)/(2*v) := by
  have hQ : 0≤U/v := div_nonneg hU hv.le
  have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (U/v)) hv.le
  have h1 := mul_le_mul_of_nonneg_left (R41_exp_quadratic_upper (U/v)) hv.le
  rw [max_eq_right hQ] at h1
  have e0 : v*(U/v+1)=v+U := by field_simp <;> ring
  have e1 : v*(1+U/v+(U/v)^2*Real.exp (U/v)/2)=
      v+U+U^2*Real.exp (U/v)/(2*v) := by field_simp <;> ring
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨by linarith only [h0],by linarith only [h1]⟩

/-- Exact affine compensation; the time-floor charge is retained. -/
theorem R43_early_gap_time_scalar
    (A₀ A₁ U₀ U₁ E₀ E₁ σ₀ σ₁ : ℝ)
    (hA : A₀=A₁) :
    (A₀-U₀-E₀-σ₀)-(A₁-U₁-E₁-σ₁)=
      (U₁-U₀)+(E₁-E₀)+(σ₁-σ₀) := by
  rw [hA]
  ring

theorem R43_early_contact_interpolation {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : 0 < s+3*d) :
    (s+6*d)^2/(s+3*d)≤ s+12*d := by
  apply (div_le_iff₀ h).mpr
  nlinarith only [mul_nonneg hs hd]

#print axioms R43_exp_remainder_bound
#print axioms R43_early_contact_interpolation
end StrongMaximalEndpoint
