import StrongMaximal.ChangedActionPolynomial

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem saddleMean_abs_le_five (a θ : ℝ) (ha : 0 ≤ a) (ha3 : a ≤ 3)
    (hθ : θ ≤ 1/12) : |saddleMean a θ| ≤ 5 := by
  have hr : 0 < 1-θ := by linarith
  have hp := tiltedActionP_nonneg a θ
  have hp1 := tiltedActionP_le_one a θ
  have hinv : (1-θ)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ hr]
    linarith
  unfold saddleMean
  rw [abs_of_nonneg (add_nonneg (inv_nonneg.mpr hr.le) (mul_nonneg ha hp))]
  have hmul := mul_le_mul_of_nonneg_left hp1 ha
  linarith

/-- Translate the ENNReal conjugacy into the exact signed real expectation
used in equation (10). No assumption on the candidate action is needed. -/
theorem normalizedPayoffBridge_real (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ : θ < 1) :
    let y := saddleMean a θ
    let x := ((t+1:ℕ):ℝ)*y
    ((∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) /
      referencePayoff a N (t+1) x).toReal =
      (actionMGF c θ / actionMGF a θ).toReal *
        (∫ z, normalizedTiltedPayoff a θ N t (y-z) ∂tiltedIncrement c θ) := by
  dsimp only
  let D := centeredWeightedPayoff a θ N (t+1) 0
  let G := fun z => centeredWeightedPayoff a θ N t (saddleMean a θ-z)
  let W := fun z => G z / D
  have hD0 : D ≠ 0 := (centeredPayoff_pos a θ (t+1) hθ 0 (N:=N)).ne'
  have hgm : Measurable G :=
    (measurable_centeredWeightedPayoff a θ N t hθ).comp (measurable_const.sub measurable_id)
  have hm : Measurable W := by unfold W; simp_rw [div_eq_mul_inv]; exact hgm.mul measurable_const
  have ht : ∀ᵐ z ∂tiltedIncrement c θ, W z < ⊤ := by
    filter_upwards with z
    have hG : G z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (centeredPayoff_le a θ hN t hθ0 hθ _)
    exact lt_top_iff_ne_top.2 (ENNReal.div_ne_top hG hD0)
  have hbridge := normalizedPayoffBridge a c θ hN t hθ0 hθ
    (F := fun _ => (1 : ℝ≥0∞)) measurable_const
  dsimp only at hbridge
  simp only [mul_one] at hbridge
  rw [hbridge,ENNReal.toReal_mul]
  congr 1
  change ((∫⁻ z, G z ∂tiltedIncrement c θ) / D).toReal =
    ∫ z, (W z).toReal ∂tiltedIncrement c θ
  rw [integral_toReal hm.aemeasurable ht]
  unfold W
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hgm]

/-- R41 equation (10) once the three coefficient rates and the fourth-order
pointwise remainder are supplied. All action-law differences are discharged. -/
theorem R41_changedAction_rate (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (ht : 1 ≤ (t:ℝ)) (htt : 1 ≤ (t:ℝ)*θ)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (μ D₀ K L A₁ A₂ A₃ C : ℝ) (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ))
    (hD : 0 ≤ D₀) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : |(1-θ)*a-μ| ≤ D₀*θ) (hB : |(1-θ)*c-μ| ≤ D₀*θ)
    (hac : |c-a| ≤ K*θ) (hC0 : 0 ≤ C)
    (h₁ : |A₁| ≤ L/((t:ℝ)*θ)) (h₂ : |A₂| ≤ L/(t:ℝ))
    (h₃ : |A₃| ≤ L/((t:ℝ)^2*θ)) (h₄ : C ≤ L/(t:ℝ)^2)
    (hR : ∀ x, |tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x| ≤ C*|x|^4) :
    |(∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ)-1| ≤
      ((2*D₀+15*changedActionMomentConst)*L*K)*θ/(t:ℝ) := by
  let T := (t:ℝ)
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have hKL : 0 ≤ K*θ := mul_nonneg hK hθ0.le
  have h3' : |A₃| ≤ L/T := h₃.trans (div_le_div_of_nonneg_left hL hT (by
    have hh := mul_le_mul_of_nonneg_left htt hT.le
    nlinarith only [hh]))
  have h4' : C ≤ L/T := h₄.trans (div_le_div_of_nonneg_left hL hT (by
    have hh := mul_le_mul_of_nonneg_left ht hT.le
    nlinarith only [hh]))
  have h1' : 2*(D₀*θ)*|A₁| ≤ 2*D₀*(L/T) := by
    calc
      _ ≤ 2*(D₀*θ)*(L/(T*θ)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by field_simp [hT.ne',hθ0.ne']
  have hb : |A₂|/2+|A₃|/6+C ≤ (5/3)*(L/T) := by
    linarith only [h₂,h3',h4']
  have hQ : 0 ≤ changedActionMomentConst := changedActionMomentConst_pos.le
  have hcub := R41_changedAction_polynomial_budget a c θ hN t hθ0 hθ ha hc
    μ (D₀*θ) A₁ A₂ A₃ C hμ hroot hA hB hC0
    (saddleMean_abs_le_five a θ ha ha3 hθ) hR
  refine hcub.trans ?_
  have hcub' : 2*(D₀*θ)*|A₁|+
      9*changedActionMomentConst*(|A₂|/2+|A₃|/6+C) ≤
      (2*D₀+15*changedActionMomentConst)*(L/T) := by
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 9*changedActionMomentConst by positivity)
    linarith only [h1',hh]
  calc
    _ ≤ ((2*D₀+15*changedActionMomentConst)*(L/T))*|c-a| :=
      mul_le_mul_of_nonneg_right hcub' (abs_nonneg _)
    _ ≤ ((2*D₀+15*changedActionMomentConst)*(L/T))*(K*θ) :=
      mul_le_mul_of_nonneg_left hac (by positivity)
    _ = _ := by change _ = _ / T; ring

theorem R41_near_action_factor (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (ht : 1 ≤ (t:ℝ)) (htt : 1 ≤ (t:ℝ)*θ)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (μ D₀ K L A₁ A₂ A₃ C : ℝ) (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ))
    (hD : 0 ≤ D₀) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : |(1-θ)*a-μ| ≤ D₀*θ) (hB : |(1-θ)*c-μ| ≤ D₀*θ)
    (hac : |c-a| ≤ K*θ) (hC0 : 0 ≤ C)
    (h₁ : |A₁| ≤ L/((t:ℝ)*θ)) (h₂ : |A₂| ≤ L/(t:ℝ))
    (h₃ : |A₃| ≤ L/((t:ℝ)^2*θ)) (h₄ : C ≤ L/(t:ℝ)^2)
    (hR : ∀ x, |tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x| ≤ C*|x|^4) :
    let x := ((t+1:ℕ):ℝ)*saddleMean a θ
    ∃ e : ℝ, |e| ≤ ((2*D₀+15*changedActionMomentConst)*L*K)*θ/(t:ℝ) ∧
      ((∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) /
        referencePayoff a N (t+1) x).toReal =
        (actionMGF c θ/actionMGF a θ).toReal*(1+e) := by
  dsimp only
  let H := ∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ
  refine ⟨H-1, R41_changedAction_rate a c θ hN t ht htt hθ0 hθ ha ha3 hc
    μ D₀ K L A₁ A₂ A₃ C hμ hroot hD hK hL hA hB hac hC0 h₁ h₂ h₃ h₄ hR, ?_⟩
  rw [normalizedPayoffBridge_real a c θ hN t hθ0 (by linarith)]
  change _*H = _*(1+(H-1))
  ring

#print axioms normalizedPayoffBridge_real
#print axioms R41_changedAction_rate
#print axioms R41_near_action_factor
end StrongMaximalEndpoint
