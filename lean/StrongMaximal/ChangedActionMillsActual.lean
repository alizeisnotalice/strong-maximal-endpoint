import StrongMaximal.ChangedActionMillsValue

open MeasureTheory
namespace StrongMaximalEndpoint
open scoped ENNReal

noncomputable def R41_millsValueConst : ℝ :=
  2*(2*R41_centerConst 1+3*R41_densityConst 2)/halfNormalFloor

/-- The zero-order Mills correction at the actual tilted mean. This
is uniform over finite terminals N≥1; time and tilt derivatives in (4)
are separate obligations. -/
theorem R41_mills_value_actual (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+3:ℕ):ℝ)*θ^2) :
    let t := p+3
    let g := actualCenteredTiltedDensity a θ (p+2)
    |(centeredWeightedPayoff a θ N t 0).toReal /
        (terminalTiltMoment N 0 θ*g 0)-1| ≤ R41_millsValueConst/((t:ℝ)*θ^2) := by
  let t := p+3
  let s := tiltedStandardDeviation a θ t
  let g := actualCenteredTiltedDensity a θ (p+2)
  let G := R41_centerConst 1
  let B := R41_densityConst 2
  let M := terminalTiltMoment N 0 θ
  let M₁ := terminalTiltMoment N 1 θ
  let M₂ := terminalTiltMoment N 2 θ
  let V := (centeredWeightedPayoff a θ N t 0).toReal
  let W := (2*G+3*B)/(s^3*θ^2)
  have hθ1 : θ < 1 := by linarith
  have ht : 0 < t := by dsimp [t]; omega
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ1
  have hvar : (t:ℝ) ≤ s^2 := by
    rw [tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0.le hθ1) hT.le
  have hM : 0 < M := by unfold M; rw [terminalTiltMass_exact N hθ0 hθ1]; positivity
  have hG : 0 ≤ G := by unfold G R41_centerConst; positivity [Real.pi_pos]
  have hB : 0 ≤ B := by unfold B R41_densityConst; positivity [Real.pi_pos]
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨hc,hk,he,_⟩ := R41_denominator_gate a θ (m:=p) (by omega)
    ha hθ0 hθ hCut hSkew hErr hWidth
  have hf : halfNormalFloor/(2*s) ≤ g 0 :=
    actualCenteredTiltedDensity_mid_floor a θ p ha hθ0.le hθ hc hk
      ((R41_tiltedZeroBudget_le a θ p (by omega) ha hθ).trans he)
      (show |(0:ℝ)| ≤ s/2 by simpa only [abs_zero] using (by positivity : 0 ≤ s/2))
  have hf0 : 0 < halfNormalFloor/(2*s) := by positivity [halfNormalFloor_pos]
  have hg0 : 0 < g 0 := hf0.trans_le hf
  have hg : ContDiff ℝ 2 g :=
    (actualCenteredTiltedDensity_higher_bound a θ p 2 (by omega) ha hθ0.le hθ).1
  have hD₁ : |deriv g 0| ≤ G/s^3 := by
    simpa only [iteratedDeriv_one] using R41_density_odd a θ hp ha hθ0.le hθ 1 (Or.inl rfl)
  have hD₂ (u : ℝ) : |iteratedDeriv 2 g u| ≤ B/s^3 :=
    R41_density_uniform a θ hp ha hθ0.le hθ 2 (by decide) u
  have hConv := centeredWeightedPayoff_toReal_eq_shifted_convolution a θ N (k:=p+2)
    (by omega) hθ1 0
  have hVD : |V-M*g 0| ≤ (G/s^3)*M₁+(B/s^3/2)*M₂ := by
    change |(centeredWeightedPayoff a θ N (p+3) 0).toReal-M*g 0| ≤ _
    rw [hConv]
    simp only [zero_sub]
    apply R41_terminal_quadratic_center N hθ0 hθ1 hg.continuous
    intro u
    have h := R41_quadratic_center_control hg (B/s^3) hD₂ (-u)
    refine h.trans ?_
    simp only [abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right hD₁ (abs_nonneg u)) le_rfl
  have hm1 : M₁ ≤ (2/θ)*M := by
    apply (div_le_iff₀ hM).1
    have h := terminalTiltMoment_normalized_le hN 1 hθ0 (by linarith)
    simpa [M₁,M,div_eq_mul_inv] using h
  have hm2 : M₂ ≤ (6/θ^2)*M := by
    apply (div_le_iff₀ hM).1
    have h := terminalTiltMoment_normalized_le hN 2 hθ0 (by linarith)
    simpa [M₂,M,div_eq_mul_inv,Nat.factorial] using h
  have hθp : θ^2 ≤ θ := by
    nlinarith only [mul_le_mul_of_nonneg_right hθ1.le hθ0.le]
  have hm1' : M₁ ≤ (2/θ^2)*M := hm1.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos hθ0 2) hθp) hM.le)
  have hNum : |V-M*g 0| ≤ M*W := by
    refine hVD.trans ((add_le_add (mul_le_mul_of_nonneg_left hm1' (by positivity))
      (mul_le_mul_of_nonneg_left hm2 (by positivity))).trans_eq ?_)
    unfold W
    ring
  change |V/(M*g 0)-1| ≤ _
  have hDen : 0 < M*g 0 := mul_pos hM hg0
  calc
    _ = |V-M*g 0|/(M*g 0) := by
      have he : V/(M*g 0)-1 = (V-M*g 0)/(M*g 0) := by field_simp [hM.ne',hg0.ne']
      rw [he,abs_div,abs_of_pos hDen]
    _ ≤ (M*W)/(M*g 0) := div_le_div_of_nonneg_right hNum hDen.le
    _ ≤ (M*W)/(M*(halfNormalFloor/(2*s))) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hM hf0)
        (mul_le_mul_of_nonneg_left hf hM.le)
    _ = R41_millsValueConst/(s^2*θ^2) := by
      unfold R41_millsValueConst W G B
      field_simp [hM.ne',hs.ne',hθ0.ne',halfNormalFloor_pos.ne']
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by unfold R41_millsValueConst; positivity [halfNormalFloor_pos])
      (by positivity) (mul_le_mul_of_nonneg_right hvar (sq_nonneg _))

#print axioms R41_mills_value_actual
end StrongMaximalEndpoint
