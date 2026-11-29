import StrongMaximal.ChangedActionOddPayoff
import StrongMaximal.ChangedActionThirdPhysical
import StrongMaximal.ChangedActionFloorGate
import StrongMaximal.ChangedActionScale
import StrongMaximal.TiltedDensityCenterParity
import StrongMaximal.TiltedPayoffConcreteDerivatives

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def R41_densityConst (j : ℕ) : ℝ :=
  |gaussianPowerMoment (1/104) j + R41_geomConst j| / (2*Real.pi)

noncomputable def R41_centerConst (j : ℕ) : ℝ :=
  5*43*|edgeG 0|/2 + 13*|R41_errorConst j|/(2*Real.pi)

private theorem densityConst_nonneg (j : ℕ) : 0 ≤ R41_densityConst j := by
  unfold R41_densityConst
  positivity [Real.pi_pos]

private theorem centerConst_nonneg (j : ℕ) : 0 ≤ R41_centerConst j := by
  unfold R41_centerConst
  positivity [Real.pi_pos]

theorem R41_density_uniform (a θ : ℝ) {p : ℕ} (hp : 9 ≤ p)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
    let s := tiltedStandardDeviation a θ (p+3)
    |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) x| ≤
      R41_densityConst j/s^(j+1) := by
  let s := tiltedStandardDeviation a θ (p+3)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  have bd := (actualCenteredTiltedDensity_higher_bound a θ p j (by omega) ha hθ0 hθ).2 x
  have hB := R41_actualTiltedOrderBudget_le a θ (p+3-(j+2)) j (by omega) ha hθ
  have hB' := hB.trans (le_abs_self _)
  refine bd.trans ?_
  change _/(2*Real.pi*s^(j+1)) ≤ _
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hB' (by positivity [Real.pi_pos])
    _ = _ := by unfold R41_densityConst; rw [div_div]

private theorem R41_density_odd_algebra {s T U K b E : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hsT : s ≤ 13*T) (hE : 0 ≤ E)
    (hK : |K| ≤ 43/s) (hb : |b| ≤ 5*|edgeG 0|/2) (j : ℕ)
    (herr : |U-K*b/s^(j+1)| ≤ (E/T)/(2*Real.pi*s^(j+1))) :
    |U| ≤ (5*43*|edgeG 0|/2+13*E/(2*Real.pi))/s^(j+2) := by
  have hd : 0 < 2*Real.pi := by positivity [Real.pi_pos]
  have hK' : |K*b/s^(j+1)| ≤ (5*43*|edgeG 0|/2)/s^(j+2) := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^(j+1))]
    calc
      _ ≤ (43/s*(5*|edgeG 0|/2))/s^(j+1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hK hb (abs_nonneg _) (by positivity)) (by positivity)
      _ = _ := by rw [show s^(j+2) = s^(j+1)*s by rw [← pow_succ]]; ring
  have hE' : (E/T)/(2*Real.pi*s^(j+1)) ≤ (13*E/(2*Real.pi))/s^(j+2) := by
    have hET : E/T ≤ 13*E/s := by
      apply (le_div_iff₀ hs).mpr
      have h := mul_le_mul_of_nonneg_right hsT (show 0 ≤ E/T by positivity)
      calc
        E/T*s = s*(E/T) := by ring
        _ ≤ 13*T*(E/T) := h
        _ = 13*E := by field_simp [hT.ne']
    calc
      _ ≤ (13*E/s)/(2*Real.pi*s^(j+1)) :=
        div_le_div_of_nonneg_right hET (by positivity)
      _ = _ := by rw [show s^(j+2) = s^(j+1)*s by rw [← pow_succ]]; ring
  calc
    |U| ≤ |U-K*b/s^(j+1)| + |K*b/s^(j+1)| := by
      simpa only [sub_add_cancel] using abs_add_le (U-K*b/s^(j+1)) (K*b/s^(j+1))
    _ ≤ _ := (add_le_add (herr.trans hE') hK').trans_eq (by ring)

theorem R41_density_odd (a θ : ℝ) {p : ℕ} (hp : 9 ≤ p)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (j : ℕ) (hj : j=1 ∨ j=3) :
    let t := p+3
    let s := tiltedStandardDeviation a θ t
    |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) 0| ≤
      R41_centerConst j/s^(j+2) := by
  let t := p+3
  let s := tiltedStandardDeviation a θ t
  let k := tiltedSkewness a θ t
  have ht : 0 < t := by dsimp [t]; omega
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have hν := tiltedVariance_le_thirteen a θ ha hθ
  have hS : s^2 ≤ 13*(t:ℝ) := by
    rw [tiltedStd_sq a θ t hθ1]
    exact mul_le_mul_of_nonneg_left hν hT.le |>.trans_eq (by ring)
  have hsT : s ≤ 13*(t:ℝ) := by
    by_contra! h
    have hx := mul_pos (sub_pos.mpr h) (show 0 < s+13*(t:ℝ) by positivity)
    have ht2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 13*(t:ℝ) by linarith)
      (show 0 ≤ 13*(t:ℝ) by positivity)
    nlinarith only [hx,ht2,hS]
  have hk := tiltedSkewness_abs_le_invStd a θ ht ha hθ0 hθ
  rcases hj with rfl | rfl
  · change _ ≤ R41_centerConst 1/s^3
    unfold R41_centerConst
    apply R41_density_odd_algebra hs hT hsT (abs_nonneg _) hk
      (b := -edgeG 0/2) (by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_nonneg (edgeG 0)]) 1
    rw [iteratedDeriv_one]
    have he := actualCenteredTiltedDensity_center_first a θ p ha hθ0 hθ
    have hB := R41_tiltedOrderBudget_le a θ p 1 (by omega) ha hθ
    have hB' : tiltedOrderBudget a θ p 1 ≤ |R41_errorConst 1|/(t:ℝ) :=
      hB.trans (div_le_div_of_nonneg_right (le_abs_self _) hT.le)
    rw [show k*(-edgeG 0/2)/s^(1+1) = -(k*edgeG 0/(2*s^2)) by ring,sub_neg_eq_add]
    exact he.trans (div_le_div_of_nonneg_right hB' (by positivity [Real.pi_pos]))
  · change _ ≤ R41_centerConst 3/s^5
    unfold R41_centerConst
    apply R41_density_odd_algebra hs hT hsT (abs_nonneg _) hk
      (b := 5*edgeG 0/2) (by rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by norm_num : (0:ℝ)<5)]) 3
    have he := actualCenteredTiltedDensity_center_third a θ p (by omega) ha hθ0 hθ
    have hB := R41_tiltedOrderBudget_le a θ (p-2) 3 (by omega) ha hθ
    have htime : p-2+(3+2)=t := by dsimp [t]; omega
    rw [htime] at hB
    have hB' : tiltedOrderBudget a θ (p-2) 3 ≤ |R41_errorConst 3|/(t:ℝ) :=
      hB.trans (div_le_div_of_nonneg_right (le_abs_self _) hT.le)
    rw [show k*(5*edgeG 0/2)/s^(3+1) = 5*k*edgeG 0/(2*s^4) by ring]
    exact he.trans (div_le_div_of_nonneg_right hB' (by positivity [Real.pi_pos]))

#print axioms R41_density_uniform
#print axioms R41_density_odd

noncomputable def R41_payoffConst : ℝ :=
  (R41_centerConst 1 + 3*R41_densityConst 2 +
   R41_centerConst 3 + 3*R41_densityConst 4) / R41_floorConst

theorem R41_payoffConst_nonneg : 0 ≤ R41_payoffConst := by
  unfold R41_payoffConst
  positivity [centerConst_nonneg 1, centerConst_nonneg 3,
    densityConst_nonneg 2, densityConst_nonneg 4, R41_floorConst_pos]

/-- The actual finite-terminal payoff has the derivative and remainder rates in
R41 §4, with a constant independent of the finite terminal parameter. -/
theorem R41_actual_payoff_rates (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    let H := normalizedTiltedPayoff a θ N t
    |iteratedDeriv 1 H 0| ≤ R41_payoffConst/((t:ℝ)*θ) ∧
    |iteratedDeriv 2 H 0| ≤ R41_payoffConst/(t:ℝ) ∧
    |iteratedDeriv 3 H 0| ≤ R41_payoffConst/((t:ℝ)^2*θ) ∧
    ∀ x, |tiltedPayoffThirdRemainder a θ N t
      (iteratedDeriv 1 H 0) (iteratedDeriv 2 H 0) (iteratedDeriv 3 H 0) x| ≤
        (R41_payoffConst/(t:ℝ)^2)*|x|^4 := by
  let t := p+3
  let H := normalizedTiltedPayoff a θ N t
  let s := tiltedStandardDeviation a θ t
  let F := R41_floorConst
  let G := R41_centerConst
  let B := R41_densityConst
  let L := R41_payoffConst
  let levels := fun j => B j/s^(j+1)
  have hθ1 : θ < 1 := by linarith
  have ht : 0 < t := by dsimp [t]; omega
  have hT : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have hF : 0 < F := R41_floorConst_pos
  have hB2 : 0 ≤ B 2 := densityConst_nonneg 2
  have hB4 : 0 ≤ B 4 := densityConst_nonneg 4
  have hG1 : 0 ≤ G 1 := centerConst_nonneg 1
  have hG3 : 0 ≤ G 3 := centerConst_nonneg 3
  have hV : (t:ℝ) ≤ s^2 := by
    rw [tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0.le hθ1) hT.le
  obtain ⟨hc,hk,he,hw⟩ := R41_denominator_gate a θ (m:=p+1) (by omega)
    ha hθ0 hθ hCut hSkew hErr hWidth
  have hD := R41_moment_denominator_floor a θ hN (p+1) (by omega) ha hθ0 hθ hc hk he hw
  have hg : ContDiff ℝ 4 (actualCenteredTiltedDensity a θ (p+2)) :=
    (actualCenteredTiltedDensity_higher_bound a θ p 4 (by omega) ha hθ0.le hθ).1
  have hlev (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
      |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) x| ≤ levels j :=
    R41_density_uniform a θ hp ha hθ0.le hθ j hj x
  have hsmooth : ContDiff ℝ 4 H :=
    (normalizedTiltedPayoff_spatial_deriv a θ N (k:=p+2) (by omega) hθ0 hθ1 4 hg levels hlev).1
  have h₁ := normalizedTiltedPayoff_odd_coefficient_le a θ hN (k:=p+2) (by omega)
    hθ0 hθ 1 s F (G 1) (B 2) hs hF hG1 hB2 hD (hg.of_le (by norm_num))
    levels (fun i hi => hlev i (hi.trans (by decide))) le_rfl
    (R41_density_odd a θ hp ha hθ0.le hθ 1 (Or.inl rfl))
  have h₃ := normalizedTiltedPayoff_odd_coefficient_le a θ hN (k:=p+2) (by omega)
    hθ0 hθ 3 s F (G 3) (B 4) hs hF hG3 hB4 hD hg
    levels hlev le_rfl (R41_density_odd a θ hp ha hθ0.le hθ 3 (Or.inr rfl))
  have h₂ := normalizedTiltedPayoff_uniform_coefficient_sized a θ hN (k:=p+2)
    (by omega) hθ0 hθ1 2 4 (by decide) s F (B 2) hs hF hD hg levels hlev le_rfl 0
  have h₄ (x : ℝ) := normalizedTiltedPayoff_uniform_coefficient_sized a θ hN (k:=p+2)
    (by omega) hθ0 hθ1 4 4 le_rfl s F (B 4) hs hF hD hg levels hlev le_rfl x
  have hLi {u : ℝ} (hu : u ≤ G 1+3*B 2+G 3+3*B 4) : u/F ≤ L :=
    div_le_div_of_nonneg_right hu hF.le
  have h1' : |iteratedDeriv 1 H 0| ≤ L/(s^2*θ) := by
    refine h₁.trans ?_
    calc
      _ = ((G 1+2*B 2)/F)/(s^2*θ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hLi (by linarith only [hG3,hB2,hB4])) (by positivity)
  have h2' : |iteratedDeriv 2 H 0| ≤ L/s^2 := by
    refine h₂.trans ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hLi (by linarith only [hG1,hG3,hB2,hB4])) (by positivity)
  have h3' : |iteratedDeriv 3 H 0| ≤ L/(s^4*θ) := by
    refine h₃.trans ?_
    calc
      _ = ((G 3+2*B 4)/F)/(s^4*θ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hLi (by linarith only [hG1,hB2,hB4])) (by positivity)
  have h4' : B 4/(F*s^4) ≤ L/s^4 := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hLi (by linarith only [hG1,hG3,hB2,hB4])) (by positivity)
  obtain ⟨hh1,hh2,hh3,hh4⟩ := R41_coefficient_time_rates hs hT hθ0 R41_payoffConst_nonneg
    hV h1' h2' h3' h4'
  refine ⟨hh1,hh2,hh3,?_⟩
  intro x
  have hR := uniform_cubic_taylor_remainder hsmooth _ h₄ x
  refine hR.trans ?_
  have h0 : 0 ≤ (B 4/(F*s^4))*|x|^4 := by positivity
  exact (div_le_self h0 (by norm_num : (1:ℝ) ≤ 24)).trans
    (mul_le_mul_of_nonneg_right hh4 (by positivity))

#print axioms R41_actual_payoff_rates

theorem R41_actual_payoff_uniform (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2) (x : ℝ) :
    |normalizedTiltedPayoff a θ N (p+3) x| ≤ R41_densityConst 0/R41_floorConst := by
  let s := tiltedStandardDeviation a θ (p+3)
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ1
  obtain ⟨hc,hk,he,hw⟩ := R41_denominator_gate a θ (m:=p+1) (by omega)
    ha hθ0 hθ hCut hSkew hErr hWidth
  have hD := R41_moment_denominator_floor a θ hN (p+1) (by omega) ha hθ0 hθ hc hk he hw
  have hg : ContDiff ℝ 0 (actualCenteredTiltedDensity a θ (p+2)) :=
    (actualCenteredTiltedDensity_higher_bound a θ p 0 (by omega) ha hθ0.le hθ).1
  have hlev (j : ℕ) (hj : j ≤ 0) (x : ℝ) :
      |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) x| ≤ R41_densityConst j/s^(j+1) :=
    R41_density_uniform a θ hp ha hθ0.le hθ j (hj.trans (by decide)) x
  have b := normalizedTiltedPayoff_uniform_coefficient_sized a θ hN (k:=p+2)
    (by omega) hθ0 hθ1 0 0 le_rfl s R41_floorConst (R41_densityConst 0) hs
    R41_floorConst_pos hD hg _ hlev le_rfl x
  simpa only [iteratedDeriv_zero, pow_zero,mul_one] using b

#print axioms R41_actual_payoff_uniform
end StrongMaximalEndpoint
