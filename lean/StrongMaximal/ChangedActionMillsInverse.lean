import StrongMaximal.ChangedActionMillsActual

namespace StrongMaximalEndpoint

private theorem R41_terminal_inv_le_tilt {N : ℕ} (hN : 0 < N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) :
    (terminalTiltMoment N 0 θ)⁻¹ ≤ θ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu : 0 < θ*(1-θ) := mul_pos hθ0 (sub_pos.mpr hθ)
  rw [terminalTiltMass_exact N hθ0 hθ,← one_div]
  calc
    _ ≤ 1/(1/(θ*(1-θ))) := one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_right (by positivity))
    _ = θ*(1-θ) := by rw [one_div_one_div]
    _ ≤ θ := by nlinarith [sq_nonneg θ]

/-- Quantitative inverse normalization, with the finite call contribution
kept as 1/N as in the use of Mills in R41 (15). -/
theorem R41_mills_inverse_from_value {N : ℕ} (hN : 0 < N)
    {θ t K V g : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (ht : 0 < t)
    (hg : 0 < g) (hSmall : 2*K ≤ t*θ^2)
    (hΔ : |V/(terminalTiltMoment N 0 θ*g)-1| ≤ K/(t*θ^2)) :
    |g/V-θ*(1-θ)| ≤ 1/(N:ℝ) + 2*K/(t*θ) := by
  let M := terminalTiltMoment N 0 θ
  let Q := V/(M*g)
  have hM : 0 < M := by
    unfold M
    rw [terminalTiltMass_exact N hθ0 hθ]
    have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
    positivity
  have hKhalf : K/(t*θ^2) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hSmall]
  have hQh : (1/2:ℝ) ≤ Q := by
    have hh := (abs_le.mp (hΔ.trans hKhalf)).1
    change -(1/2:ℝ) ≤ Q-1 at hh
    linarith
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num) hQh
  have hV : 0 < V := by
    by_contra! hv
    exact (not_lt_of_ge (show Q ≤ 0 from div_nonpos_of_nonpos_of_nonneg hv
      (mul_nonneg hM.le hg.le))) hQ
  have hInv : |Q⁻¹-1| ≤ 2*(K/(t*θ^2)) := by
    rw [show Q⁻¹-1 = -(Q-1)/Q by field_simp [hQ.ne']; ring,
      abs_div,abs_neg,abs_of_pos hQ]
    change |Q-1| ≤ _ at hΔ
    calc
      _ ≤ (K/(t*θ^2))/Q := div_le_div_of_nonneg_right hΔ hQ.le
      _ ≤ (K/(t*θ^2))/(1/2) := div_le_div_of_nonneg_left
        ((abs_nonneg _).trans hΔ) (by norm_num) hQh
      _ = _ := by ring
  have hMV : M⁻¹ ≤ θ := R41_terminal_inv_le_tilt hN hθ0 hθ
  have hRatio : g/V = M⁻¹*Q⁻¹ := by
    unfold Q
    field_simp [hM.ne',hg.ne',hV.ne']
  have he := abs_add_le (M⁻¹*(Q⁻¹-1)) (M⁻¹-θ*(1-θ))
  have he' : M⁻¹*(Q⁻¹-1)+(M⁻¹-θ*(1-θ)) = g/V-θ*(1-θ) := by rw [hRatio]; ring
  rw [he',abs_mul,abs_of_nonneg (inv_nonneg.mpr hM.le)] at he
  have hmul : M⁻¹ * |Q⁻¹-1| ≤ 2*K/(t*θ) := by
    calc
      _ ≤ θ*(2*(K/(t*θ^2))) := mul_le_mul hMV hInv (abs_nonneg _) hθ0.le
      _ = _ := by field_simp [ht.ne',hθ0.ne'] <;> ring
  exact he.trans ((add_le_add hmul (R41_terminal_inverse_mass_error hN hθ0 hθ)).trans_eq (by ring))

#print axioms R41_mills_inverse_from_value

theorem R41_mills_inverse_actual (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+3:ℕ):ℝ)*θ^2)
    (hSmall : 2*R41_millsValueConst ≤ ((p+3:ℕ):ℝ)*θ^2) :
    let t := p+3
    let g := actualCenteredTiltedDensity a θ (p+2)
    |g 0/(centeredWeightedPayoff a θ N t 0).toReal-θ*(1-θ)| ≤
      1/(N:ℝ) + 2*R41_millsValueConst/((t:ℝ)*θ) := by
  let t := p+3
  let s := tiltedStandardDeviation a θ t
  have hθ1 : θ < 1 := by linarith
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by dsimp [t]; omega)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ1
  obtain ⟨hc,hk,he,_⟩ := R41_denominator_gate a θ (m:=p) (by omega)
    ha hθ0 hθ hCut hSkew hErr hWidth
  have hg0 : 0 < actualCenteredTiltedDensity a θ (p+2) 0 :=
    (show 0 < halfNormalFloor/(2*s) by positivity [halfNormalFloor_pos]).trans_le
      (actualCenteredTiltedDensity_mid_floor a θ p ha hθ0.le hθ hc hk
        ((R41_tiltedZeroBudget_le a θ p (by omega) ha hθ).trans he)
        (show |(0:ℝ)| ≤ s/2 by simpa only [abs_zero] using (by positivity : 0 ≤ s/2)))
  exact R41_mills_inverse_from_value hN hθ0 hθ1 ht hg0 hSmall
    (R41_mills_value_actual a θ hN hp ha hθ0 hθ hCut hSkew hErr hWidth)

#print axioms R41_mills_inverse_actual
end StrongMaximalEndpoint
