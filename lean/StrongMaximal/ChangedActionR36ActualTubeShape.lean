import StrongMaximal.ChangedActionR36TubeJetShape
import StrongMaximal.ChangedActionLeftSource

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3600000 in
/-- All coefficients in the actual value, first and second derivative estimates
are bounded with one constant. The signed tilt is not required to be positive. -/
theorem R36_actual_tube_coefficient_shapes (a θ ℓ α ρ D₀ C₀ C₁ C₂ : ℝ)
    (s : ℕ→ℝ) (n : ℕ) (hn : 16≤n) (ha : |a|≤3)
    (hθ : |θ|≤1/12) (hθρ : |θ|≤ρ)
    (hα : 0≤α) (haD : α≤D₀) (hs : |s (n+16)|≤((n+16:ℕ):ℝ)*ρ^2)
    (hc₀ : 0≤C₀) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (hτρ : 1≤Real.sqrt ((n+16:ℕ):ℝ)*ρ)
    (hdisp : |saddleMean a θ-ℓ|≤ρ)
    (hlog : Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*ρ^2) :
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let d := 1-θ
    let K := tiltedVariance a θ
    let F₀ := d*(R41_densityConst 0/S)
    let F₁ := d^2*(R41_densityConst 1/S^2)+|θ| *F₀
    let F₂ := d^3*(R41_densityConst 2/S^3)+2*|θ| *(d^2*(R41_densityConst 1/S^2))+θ^2*F₀
    let G₀ := K*(d*C₀/Real.sqrt (n:ℝ))
    let G₁ := K*(d^2*C₁/(n:ℝ)+|θ| *(d*C₀/Real.sqrt (n:ℝ)))
    let G₂ := K*(d^3*C₂/(Real.sqrt (n:ℝ))^3+2*|θ| *(d^2*C₁/(n:ℝ))+θ^2*(d*C₀/Real.sqrt (n:ℝ)))
    let B := |saddleMean a θ-ℓ|+1/T
    let H := R36_harmonic t-1
    let P := α*(actionP a/8)
    let J := |s t|
    let D := 1872*(1+D₀+C₀+C₁+C₂+R41_densityConst 0+R41_densityConst 1+R41_densityConst 2)
    let C := D^4+5*D^3+3*D^2
    P*(T*F₀*B^2+G₀*H)+J*F₀≤C*τ*ρ^2 ∧
      P*(T*F₁*B^2+2*F₀*B+G₁*H)+J*F₁≤C*τ*ρ^3 ∧
      P*(T*F₂*B^2+4*F₁*B+2*F₀/T+G₂*H)+J*F₂≤C*τ*ρ^4 := by
  intro t T τ S d K F₀ F₁ F₂ G₀ G₁ G₂ B H P J D C
  let H₀ := 1+D₀+C₀+C₁+C₂+R41_densityConst 0+R41_densityConst 1+R41_densityConst 2
  have hc (j : ℕ) : 0≤R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hD₀ : 0≤D₀ := hα.trans haD
  have hH₀ : 1≤H₀ := by unfold H₀; linarith only [hD₀,hc₀,hc₁,hc₂,hc 0,hc 1,hc 2]
  have hD : 1≤D := by change 1≤1872*H₀; linarith only [hH₀]
  have hH₀p := zero_le_one.trans hH₀
  have hD₀' : D₀≤D := by change D₀≤1872*H₀; unfold H₀ at *; linarith only [hD₀,hc₀,hc₁,hc₂,hc 0,hc 1,hc 2]
  have hT : 1≤T := by unfold T t; exact_mod_cast (show 1≤n+16 by omega)
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hτ : 0<τ := Real.sqrt_pos.mpr hTp
  have hτ₁ : 1≤τ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT
  have hτ₂ : τ^2=T := Real.sq_sqrt hTp.le
  have hN : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hNₛ : (Real.sqrt (n:ℝ))^2=(n:ℝ) := Real.sq_sqrt hN
  have hTn : T≤4*(n:ℝ) := by
    have h : (16:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    unfold T t
    push_cast
    linarith only [h]
  have hS' : τ/2≤Real.sqrt (n:ℝ) := by
    have ht' := Real.sqrt_le_sqrt hTn
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at ht'
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by simpa only [mul_comm] using ht')
  have hρ : 0≤ρ := (abs_nonneg θ).trans hθρ
  have hθ' := abs_le.mp hθ
  have hd₀ : 0≤d := by unfold d; linarith only [hθ'.2]
  have hd : d≤2 := by unfold d; linarith only [hθ'.1]
  have hK := R36_tube_variance_band a θ ha hθ
  have hK₀ : 0≤K := (by norm_num : (0:ℝ)≤1/4).trans hK.1
  have hDens := R36_density_likelihood_tube_shape τ ρ S d θ
    (R41_densityConst 0) (R41_densityConst 1) (R41_densityConst 2) H₀
    hτ hρ (R36_tube_standardDeviation_zero_lower _ _) hd₀ hd hθρ hτρ
    (hc 0) (hc 1) (hc 2)
    (by unfold H₀; linarith only [hD₀,hc₀,hc₁,hc₂,hc 1,hc 2])
    (by unfold H₀; linarith only [hD₀,hc₀,hc₁,hc₂,hc 0,hc 2])
    (by unfold H₀; linarith only [hD₀,hc₀,hc₁,hc₂,hc 0,hc 1])
  obtain ⟨⟨hf₀,kf₀⟩,⟨hf₁,kf₁⟩,⟨hf₂,kf₂⟩⟩ := hDens
  have hAux := R36_auxiliary_likelihood_tube_shape τ ρ (Real.sqrt (n:ℝ)) d θ K C₀ C₁ C₂ H₀
    hτ hρ hS' hd₀ hd hθρ hτρ hK₀ hK.2 hc₀ hc₁ hc₂
    (by unfold H₀; linarith only [hD₀,hc₁,hc₂,hc 0,hc 1,hc 2])
    (by unfold H₀; linarith only [hD₀,hc₀,hc₂,hc 0,hc 1,hc 2])
    (by unfold H₀; linarith only [hD₀,hc₀,hc₁,hc 0,hc 1,hc 2])
  obtain ⟨⟨hg₀,kg₀⟩,⟨hg₁,kg₁⟩,⟨hg₂,kg₂⟩⟩ := hAux
  have eg₀ : G₀=K*(d*(C₀/Real.sqrt (n:ℝ))) := by unfold G₀; ring
  have eg₁ : G₁=K*(d^2*(C₁/(Real.sqrt (n:ℝ))^2)+|θ| *(d*(C₀/Real.sqrt (n:ℝ)))) := by
    unfold G₁; rw [hNₛ]; ring
  have eg₂ : G₂=K*(d^3*(C₂/(Real.sqrt (n:ℝ))^3)+2*|θ| *(d^2*(C₁/(Real.sqrt (n:ℝ))^2))+θ^2*(d*(C₀/Real.sqrt (n:ℝ)))) := by
    unfold G₂; rw [hNₛ]; ring
  have hF₀ : 0≤F₀ := hf₀
  have hF₁ : 0≤F₁ := hf₁
  have hF₂ : 0≤F₂ := hf₂
  have hG₀ : 0≤G₀ := eg₀ ▸ hg₀
  have hG₁ : 0≤G₁ := eg₁ ▸ hg₁
  have hG₂ : 0≤G₂ := eg₂ ▸ hg₂
  have hDmon (M : ℝ) (hM : M≤1872) : M*H₀≤D := mul_le_mul_of_nonneg_right hM hH₀p
  have f₀ : F₀≤D/τ := kf₀.trans (div_le_div_of_nonneg_right (hDmon 2 (by norm_num)) hτ.le)
  have f₁ : F₁≤D*ρ/τ := kf₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDmon 6 (by norm_num)) hρ) hτ.le)
  have f₂ : F₂≤D*ρ^2/τ := kf₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDmon 18 (by norm_num)) (sq_nonneg ρ)) hτ.le)
  have g₀ : G₀≤D/τ := eg₀ ▸ kg₀.trans (div_le_div_of_nonneg_right (hDmon 52 (by norm_num)) hτ.le)
  have g₁ : G₁≤D*ρ/τ := eg₁ ▸ kg₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDmon 312 (by norm_num)) hρ) hτ.le)
  have g₂ : G₂≤D*ρ^2/τ := eg₂ ▸ kg₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDmon 1872 le_rfl) (sq_nonneg ρ)) hτ.le)
  have hB₀ : 0≤B := by unfold B; positivity
  have hInv : 1/T≤ρ := by
    apply (div_le_iff₀ hTp).2
    have h := mul_le_mul_of_nonneg_right hτ₁ (show 0≤τ*ρ by positivity)
    nlinarith only [hτ₂,h,hτρ,mul_le_mul_of_nonneg_right (le_of_eq hτ₂) hρ]
  have hB : B≤D*ρ := by
    have hD₂ : 2≤D := by change 2≤1872*H₀; linarith only [hH₀]
    unfold B; nlinarith only [hdisp,hInv,mul_le_mul_of_nonneg_right hD₂ hρ]
  have hH := R41_R36_harmonic_bounds t (by unfold t; omega)
  have hHL : H≤D*τ^2*ρ^2 := by
    rw [hτ₂]
    exact hH.2.trans (hlog.trans (by
      have e := mul_le_mul_of_nonneg_right hD (show 0≤T*ρ^2 by positivity)
      nlinarith only [e]))
  have hP : 0≤P := by unfold P; positivity [actionP_pos a]
  have hpD : P≤D := by
    have hP₁ := actionP_le_one a
    have h := mul_le_mul_of_nonneg_left (show actionP a/8≤1 by linarith only [hP₁]) hα
    unfold P
    exact (by simpa only [mul_one] using h : α*(actionP a/8)≤α).trans (haD.trans hD₀')
  have h := R36_potential_likelihood_numeric τ ρ D P J H B F₀ F₁ F₂ G₀ G₁ G₂
    hτ hρ hτρ hD hP (abs_nonneg _) hH.1 hB₀ hF₀ hF₁ hF₂ hG₀ hG₁ hG₂
    hpD (by simpa only [hτ₂] using hs) hHL hB f₀ f₁ f₂ g₀ g₁ g₂
  simpa only [hτ₂] using h

#print axioms R36_actual_tube_coefficient_shapes
end StrongMaximalEndpoint
