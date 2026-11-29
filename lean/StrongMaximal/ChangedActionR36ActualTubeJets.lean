import StrongMaximal.ChangedActionR36ActualTubeShape

namespace StrongMaximalEndpoint
open scoped ENNReal

set_option maxHeartbeats 4000000 in
/-- The actual potential and its two spatial derivatives have calibrated
likelihood budgets on the central tube. The constant is uniform in the
terminal cap N, the signed tilt, the time, and the reachable displacement. -/
theorem R36_actual_uniform_tube_potential_jets (D₀ : ℝ) (hD₀ : 0≤D₀) :
    ∃ C : ℝ, 0≤C ∧
    ∀ (a θ ℓ α ρ : ℝ) (s : ℕ→ℝ) (n N : ℕ),
      0<N → 16≤n → 0≤a → |a|≤3 → |(1-θ)*a|≤3 → |θ|≤1/32 → |θ|≤ρ →
      0≤α → α≤D₀ → |s (n+16)|≤((n+16:ℕ):ℝ)*ρ^2 → |saddleMean a θ-ℓ|≤ρ →
      1≤Real.sqrt ((n+16:ℕ):ℝ)*ρ → Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*ρ^2 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let r := (t:ℝ)*saddleMean a θ
      let τ := Real.sqrt (t:ℝ)
      let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
      let U := R41_poissonPotential a ℓ α s t
      ∀ z≥0, |U (r-z)|≤(C*τ*ρ^2)*A*Real.exp (z/16) ∧
        |deriv U (r-z)|≤(C*τ*ρ^3)*A*Real.exp (z/16) ∧
        |deriv (deriv U) (r-z)|≤(C*τ*ρ^4)*A*Real.exp (z/16) := by
  obtain ⟨k₀,hk₀,H₀⟩ := R36_actual_potential_weighted_likelihood_value
  obtain ⟨k₁₀,k₁₁,hk₁₀,hk₁₁,H₁⟩ := R36_actual_potential_weighted_likelihood_first
  obtain ⟨k₂₀,k₂₁,k₂₂,hk₂₀,hk₂₁,hk₂₂,H₂⟩ := R36_actual_potential_weighted_likelihood_second
  let Cfun := fun x y z : ℝ =>
    let D := 1872*(1+D₀+x+y+z+R41_densityConst 0+R41_densityConst 1+R41_densityConst 2)
    D^4+5*D^3+3*D^2
  have hc (j : ℕ) : 0≤R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hcF (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤Cfun x y z := by
    have e₀ := hc 0
    have e₁ := hc 1
    have e₂ := hc 2
    unfold Cfun
    positivity
  let C₀ := Cfun k₀ 0 0
  let C₁ := Cfun k₁₀ k₁₁ 0
  let C₂ := Cfun k₂₀ k₂₁ k₂₂
  have hC₀ : 0≤C₀ := hcF _ _ _ hk₀ le_rfl le_rfl
  have hC₁ : 0≤C₁ := hcF _ _ _ hk₁₀ hk₁₁ le_rfl
  have hC₂ : 0≤C₂ := hcF _ _ _ hk₂₀ hk₂₁ hk₂₂
  let C := 8321*(C₀+C₁+C₂)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro a θ ℓ α ρ s n N hN hn ha ha' hscaled hθ hθρ hα haD hs hdisp hτρ hlog hCut hSkew hErr t r τ A U z hz
  have hθG := hθ.trans (by norm_num : (1/32:ℝ)≤1/12)
  have hθS := (le_abs_self θ).trans (hθ.trans (by norm_num : (1/32:ℝ)≤3/64))
  have hnp : 0<n := by omega
  have hT : 0<(t:ℝ) := by unfold t; positivity
  have hτ : 0≤τ := Real.sqrt_nonneg _
  have hρ : 0≤ρ := (abs_nonneg θ).trans hθρ
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hB : r/(t:ℝ)=saddleMean a θ := by unfold r; field_simp [hT.ne']
  have e₀ := (R36_actual_tube_coefficient_shapes a θ ℓ α ρ D₀ k₀ 0 0 s n hn ha' hθG hθρ
    hα haD hs hk₀ le_rfl le_rfl hτρ hdisp hlog).1
  have e₁ := (R36_actual_tube_coefficient_shapes a θ ℓ α ρ D₀ k₁₀ k₁₁ 0 s n hn ha' hθG hθρ
    hα haD hs hk₁₀ hk₁₁ le_rfl hτρ hdisp hlog).2.1
  have e₂ := (R36_actual_tube_coefficient_shapes a θ ℓ α ρ D₀ k₂₀ k₂₁ k₂₂ s n hn ha' hθG hθρ
    hα haD hs hk₂₀ hk₂₁ hk₂₂ hτρ hdisp hlog).2.2
  have h₀ := (H₀ a θ ℓ α s n ha hα hscaled hθS hnp).2 z hz
  have h₁ := ((H₁ a θ ℓ α s n N hN ha hα ha' hscaled hθS hnp hCut hSkew hErr).2 z hz).2
  have h₂ := ((H₂ a θ ℓ α s n N hN ha hα ha' hscaled hθS hnp hCut hSkew hErr).2 z hz).2
  let T := (t:ℝ)
  let d := 1-θ
  let S := tiltedStandardDeviation ((1-θ)*a) 0 t
  let K := tiltedVariance a θ
  let F₀ := d*(R41_densityConst 0/S)
  let F₁ := d^2*(R41_densityConst 1/S^2)+|θ| *F₀
  let F₂ := d^3*(R41_densityConst 2/S^3)+2*|θ| *(d^2*(R41_densityConst 1/S^2))+θ^2*F₀
  let G₀ := K*(d*k₀/Real.sqrt (n:ℝ))
  let G₁ := K*(d^2*k₁₁/(n:ℝ)+|θ| *(d*k₁₀/Real.sqrt (n:ℝ)))
  let G₂ := K*(d^3*k₂₂/(Real.sqrt (n:ℝ))^3+2*|θ| *(d^2*k₂₁/(n:ℝ))+θ^2*(d*k₂₀/Real.sqrt (n:ℝ)))
  let B := |saddleMean a θ-ℓ|+1/T
  let H := R36_harmonic t-1
  let P := α*(actionP a/8)
  let J := |s t|
  let b := |r/T-ℓ|+1/T
  have hb : b=B := by unfold b B T; rw [hB]
  let M₀ := P*(T*F₀*B^2+G₀*H)+J*F₀
  let M₁ := P*(T*F₁*B^2+2*F₀*B+G₁*H)+J*F₁
  let M₂ := P*(T*F₂*B^2+4*F₁*B+2*F₀/T+G₂*H)+J*F₂
  change |U (r-z)|≤(8321*(P*(T*F₀*b^2+G₀*H)+J*F₀))*A*Real.exp (z/16) at h₀
  change |deriv U (r-z)|≤(8321*(P*(T*F₁*b^2+2*F₀*b+G₁*H)+J*F₁))*A*Real.exp (z/16) at h₁
  change |deriv (deriv U) (r-z)|≤
    (8321*(P*(T*F₂*b^2+4*F₁*b+2*F₀/T+G₂*H)+J*F₂))*A*Real.exp (z/16) at h₂
  rw [hb] at h₀ h₁ h₂
  change M₀≤C₀*τ*ρ^2 at e₀
  change M₁≤C₁*τ*ρ^3 at e₁
  change M₂≤C₂*τ*ρ^4 at e₂
  have out (M X : ℝ) (j : ℕ) (hX : X≤C₀+C₁+C₂) (h : M≤X*τ*ρ^j) :
      (8321*M)*A*Real.exp (z/16)≤(C*τ*ρ^j)*A*Real.exp (z/16) := by
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hτ) (pow_nonneg hρ j)
    have hh := mul_le_mul_of_nonneg_left (h.trans hx) (by norm_num : (0:ℝ)≤8321)
    have e : 8321*((C₀+C₁+C₂)*τ*ρ^j)=C*τ*ρ^j := by unfold C; ring
    rw [e] at hh
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hA) (Real.exp_nonneg _)
  exact ⟨h₀.trans (out M₀ C₀ 2 (by linarith only [hC₁,hC₂]) e₀),
    h₁.trans (out M₁ C₁ 3 (by linarith only [hC₀,hC₂]) e₁),
    h₂.trans (out M₂ C₂ 4 (by linarith only [hC₀,hC₁]) e₂)⟩

#print axioms R36_actual_uniform_tube_potential_jets
end StrongMaximalEndpoint
