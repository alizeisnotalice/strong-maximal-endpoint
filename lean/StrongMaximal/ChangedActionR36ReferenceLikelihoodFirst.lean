import StrongMaximal.ChangedActionR36SignedReferenceSecond

namespace StrongMaximalEndpoint

/-- Separates the original finite terminal's survival term from the signed
saddle likelihood. This avoids dividing a uniform far-left bound by f_t. -/
theorem R36_signed_reference_first_with_likelihood (a μ θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ))
    (hθ : θ≤1/32) (hscaled : |(1-θ)*a|≤3) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let f := R41_referenceDensity a t
    let v := fun x => (referencePayoff a N t x).toReal
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let B := R41_densityConst 0/S
    0≤B ∧ ∀ z≥0, |deriv v (r-z)|≤ B*A*Real.exp (z/16)+v (r-z)/(N:ℝ) := by
  intro t r f v S A B
  let D := (1-θ)*B
  have ht : θ<1 := by linarith
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hB : 0 ≤ B := by unfold B R41_densityConst; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hf₀ : ∀ x,0≤f x := fun x => (R41_referenceDensity_bounds ha t x).1
  have hDb (z : ℝ) (hz : 0≤z) : f (r-z)≤(A*D)*Real.exp (θ*z) := by
    have H := R36_signed_shifted_density_value a θ hp hscaled ht z
    exact ((le_abs_self _).trans H).trans_eq (by unfold D; ring)
  refine ⟨hB,?_⟩
  intro z hz
  have hE := R36_backward_bound_by_signed_density f ht hf₀ hDb z hz
  have H := R36_actual_reference_deriv_relative a μ ha hμ hN (t:=t) (by unfold t; omega) (r-z)
  have hV : 0 < v (r-z) := (R36_reference_toReal_finite a hN t (r-z)).1
  change |deriv v (r-z)|/v (r-z)≤R36_exponentialBackward f (r-z)/v (r-z)+1/(N:ℝ) at H
  have h := (div_le_iff₀ hV).mp H
  have e : (R36_exponentialBackward f (r-z)/v (r-z)+1/(N:ℝ))*v (r-z) =
    R36_exponentialBackward f (r-z)+v (r-z)/(N:ℝ) := by field_simp [hV.ne'] <;> ring
  rw [e] at h
  have he : A*D*Real.exp (θ*z)/(1-θ)=B*A*Real.exp (θ*z) := by
    unfold D
    field_simp [sub_ne_zero.mpr ht.ne']
    <;> ring
  rw [he] at hE
  have hx := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hθ hz,hz] : θ*z≤z/16)
  exact h.trans (add_le_add (hE.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hB hA))) le_rfl)

#print axioms R36_signed_reference_first_with_likelihood
end StrongMaximalEndpoint
