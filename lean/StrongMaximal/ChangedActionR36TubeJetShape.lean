import StrongMaximal.ChangedActionR36PhysicalTubeScale

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2000000 in
/-- The pre-weighted density jets appearing in the actual potential estimates
fit the tube orders 1/τ, ρ/τ, ρ²/τ. -/
theorem R36_density_likelihood_tube_shape (τ ρ S d θ c₀ c₁ c₂ D : ℝ)
    (hτ : 0<τ) (hρ : 0≤ρ) (hS : τ≤S) (hd₀ : 0≤d) (hd : d≤2)
    (hθ : |θ|≤ρ) (hτρ : 1≤τ*ρ)
    (hc₀ : 0≤c₀) (hc₁ : 0≤c₁) (hc₂ : 0≤c₂)
    (hC₀ : c₀≤D) (hC₁ : c₁≤D) (hC₂ : c₂≤D) :
    let F₀ := d*(c₀/S)
    let F₁ := d^2*(c₁/S^2)+|θ| *F₀
    let F₂ := d^3*(c₂/S^3)+2*|θ| *(d^2*(c₁/S^2))+θ^2*F₀
    (0≤F₀ ∧ F₀≤2*D/τ) ∧ (0≤F₁ ∧ F₁≤6*D*ρ/τ) ∧
      (0≤F₂ ∧ F₂≤18*D*ρ^2/τ) := by
  intro F₀ F₁ F₂
  have hD : 0≤D := hc₀.trans hC₀
  have hSp : 0<S := hτ.trans_le hS
  have hI : τ⁻¹≤ρ := by
    rw [← one_div]
    exact (div_le_iff₀ hτ).2 (by nlinarith only [hτρ])
  have hi : 0≤τ⁻¹ := inv_nonneg.mpr hτ.le
  have hp (c : ℝ) (j : ℕ) (hc : 0≤c) (hC : c≤D) :
      c/S^(j+1)≤D*ρ^j/τ := by
    have h := (div_le_div_of_nonneg_right hC (pow_nonneg hSp.le (j+1))).trans
      (div_le_div_of_nonneg_left hD (pow_pos hτ (j+1)) (pow_le_pow_left₀ hτ.le hS (j+1)))
    refine h.trans ?_
    rw [pow_succ]
    calc
      D/(τ^j*τ) = D*(τ⁻¹)^j/τ := by
        rw [inv_pow,div_mul_eq_div_div,div_eq_mul_inv D (τ^j)]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi hI j) hD) hτ.le
  have hF₀ : 0≤F₀ := by unfold F₀; positivity
  have hf₀ := hp c₀ 0 hc₀ hC₀
  have hf₁ := hp c₁ 1 hc₁ hC₁
  have hf₂ := hp c₂ 2 hc₂ hC₂
  norm_num at hf₀ hf₁ hf₂
  have k₀ : F₀≤2*D/τ :=
    (mul_le_mul hd hf₀ (by positivity) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have k₁ : d^2*(c₁/S^2)≤4*D*ρ/τ := by
    refine (mul_le_mul (pow_le_pow_left₀ hd₀ hd 2) hf₁ (by positivity) (by positivity)).trans_eq ?_
    ring
  have k₂ : d^3*(c₂/S^3)≤8*D*ρ^2/τ := by
    refine (mul_le_mul (pow_le_pow_left₀ hd₀ hd 3) hf₂ (by positivity) (by positivity)).trans_eq ?_
    ring
  have b₁ := mul_le_mul hθ k₀ hF₀ hρ
  have b₂ := mul_le_mul hθ k₁ (by positivity : 0≤d^2*(c₁/S^2)) hρ
  have b₃ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg θ) hθ 2) k₀ hF₀ (sq_nonneg ρ)
  rw [sq_abs] at b₃
  refine ⟨⟨hF₀,k₀⟩,⟨by unfold F₁; positivity,?_⟩,⟨by unfold F₂; positivity,?_⟩⟩
  · unfold F₁
    convert add_le_add k₁ b₁ using 1 <;> ring
  · unfold F₂
    have H := add_le_add (add_le_add k₂ (mul_le_mul_of_nonneg_left b₂ (by norm_num : (0:ℝ)≤2))) b₃
    convert H using 1 <;> ring

theorem R36_auxiliary_likelihood_tube_shape (τ ρ S d θ K c₀ c₁ c₂ D : ℝ)
    (hτ : 0<τ) (hρ : 0≤ρ) (hS : τ/2≤S) (hd₀ : 0≤d) (hd : d≤2)
    (hθ : |θ|≤ρ) (hτρ : 1≤τ*ρ) (hK₀ : 0≤K) (hK : K≤13)
    (hc₀ : 0≤c₀) (hc₁ : 0≤c₁) (hc₂ : 0≤c₂)
    (hC₀ : c₀≤D) (hC₁ : c₁≤D) (hC₂ : c₂≤D) :
    let G₀ := K*(d*(c₀/S))
    let G₁ := K*(d^2*(c₁/S^2)+|θ| *(d*(c₀/S)))
    let G₂ := K*(d^3*(c₂/S^3)+2*|θ| *(d^2*(c₁/S^2))+θ^2*(d*(c₀/S)))
    (0≤G₀ ∧ G₀≤52*D/τ) ∧ (0≤G₁ ∧ G₁≤312*D*ρ/τ) ∧
      (0≤G₂ ∧ G₂≤1872*D*ρ^2/τ) := by
  intro G₀ G₁ G₂
  obtain ⟨⟨h₀,k₀⟩,⟨h₁,k₁⟩,⟨h₂,k₂⟩⟩ := R36_density_likelihood_tube_shape (τ/2) (2*ρ) S d θ
    c₀ c₁ c₂ D (by positivity) (by positivity) hS hd₀ hd
    (by linarith only [hθ,hρ]) (by nlinarith only [hτρ])
    hc₀ hc₁ hc₂ hC₀ hC₁ hC₂
  refine ⟨⟨mul_nonneg hK₀ h₀,?_⟩,⟨mul_nonneg hK₀ h₁,?_⟩,⟨mul_nonneg hK₀ h₂,?_⟩⟩
  · exact (mul_le_mul hK k₀ h₀ (by norm_num : (0:ℝ)≤13)).trans_eq
      (by field_simp [hτ.ne'] <;> ring)
  · exact (mul_le_mul hK k₁ h₁ (by norm_num : (0:ℝ)≤13)).trans_eq
      (by field_simp [hτ.ne'] <;> ring)
  · exact (mul_le_mul hK k₂ h₂ (by norm_num : (0:ℝ)≤13)).trans_eq
      (by field_simp [hτ.ne'] <;> ring)

#print axioms R36_density_likelihood_tube_shape
#print axioms R36_auxiliary_likelihood_tube_shape
end StrongMaximalEndpoint
