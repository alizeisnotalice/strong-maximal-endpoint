import StrongMaximal.ChangedActionR43MatchedActionGain

namespace StrongMaximalEndpoint
open Set MeasureTheory

/-- Uniform untruncated second moment about any bounded action anchor.
Large action shifts are paid for by the exponentially small Bernoulli mass. -/
theorem R43_action_shifted_square_uniform (a c : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3) (hc : 0 ≤ c) :
    0 ≤ tiltedVariance c 0+(actionMean c-a)^2 ∧
    tiltedVariance c 0+(actionMean c-a)^2 ≤ 12 := by
  let p := actionP c
  have hp : 0≤p := (actionP_pos c).le
  have hp' : p≤1 := actionP_le_one c
  have he := Real.exp_pos c
  have h₁ : c*p ≤ 1 := by
    unfold p actionP
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0<1+Real.exp c by positivity)).2
    linarith only [Real.add_one_le_exp c]
  have h₂ : c^2*p ≤ 2 := by
    have H := Real.pow_div_factorial_le_exp (x:=c) hc 2
    norm_num [Nat.factorial] at H
    unfold p actionP
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0<1+Real.exp c by positivity)).2
    linarith only [H]
  have hm₀ : 1 ≤ actionMean c := by unfold actionMean; exact le_add_of_nonneg_right (mul_nonneg hc hp)
  have hm : actionMean c ≤ 2 := by unfold actionMean; linarith only [h₁]
  have hA : |actionMean c-a| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [hm₀,ha'],by linarith only [hm,ha]⟩
  have hA' : (actionMean c-a)^2 ≤ 9 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hA 2
    norm_num [sq_abs] at H
    exact H
  have hv : tiltedVariance c 0=1+c^2*p*(1-p) := by
    unfold tiltedVariance tiltedActionP p actionP
    simp
  have hz : 0 ≤ c^2*p*(1-p) := by positivity [sub_nonneg.mpr hp']
  have HV := mul_le_mul_of_nonneg_left (show 1-p ≤ 1 by linarith only [hp])
    (show 0 ≤ c^2*p by positivity)
  rw [hv]
  exact ⟨by positivity,by linarith only [hz,HV,h₂,hA']⟩

/-- Convert the true quadratic expectation budget into the reference
action's centered derivative budget. -/
theorem R43_matched_action_derivative_budget (p K F S D v b E q η : ℝ)
    (hp : 0 ≤ p) (hS : 0 ≤ S) (hq : 0 ≤ q) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hK : |K-(F-b*S+(v+b^2)*D/2)| ≤ E)
    (hb : |b| *S+E ≤ η*q*S) :
    |p*(K-F)-p*(v+b^2)*D/2| ≤ p*η*q*S := by
  have e : p*(K-F)-p*(v+b^2)*D/2=
      p*((K-(F-b*S+(v+b^2)*D/2))-b*S) := by ring
  rw [e,abs_mul,abs_of_nonneg hp]
  have H := (abs_sub _ _).trans (add_le_add hK (show |b*S| ≤ |b| *S by rw [abs_mul,abs_of_nonneg hS]))
  have HB : E+ |b| *S ≤ η*q*S := (add_comm E (|b| *S)).le.trans hb
  exact (mul_le_mul_of_nonneg_left (H.trans HB) hp).trans_eq (by ring)

/-- Local positive curvature follows directly from the exact action
derivatives; all errors are relative to the same Taylor-anchor slope. -/
theorem R43_matched_action_curvature_budget (p p₀ S A D b δ e : ℝ)
    (hp : 0 ≤ p) (hp₀ : 0 ≤ p₀) (hp' : p ≤ 1) (hS : 0 ≤ S)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : 0 ≤ e)
    (hP : (1-δ/2)*p₀ ≤ p)
    (hA : |A-b*S| ≤ e*S) (hD : |D-S| ≤ e*S)
    (hB : |b|+2*e ≤ δ/2) :
    (1-δ)*p₀*S ≤ p*((2*p-1)*A+D) := by
  have hm : |2*p-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hp],by linarith only [hp']⟩
  have hA' : |A| ≤ (|b|+e)*S := by
    calc
      _ = |(A-b*S)+b*S| := by ring_nf
      _ ≤ |A-b*S|+|b*S| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg hS,add_mul]
        linarith only [hA]
  have hC : -((|b|+e)*S) ≤ (2*p-1)*A := by
    have H : |(2*p-1)*A| ≤ (|b|+e)*S := by
      rw [abs_mul]
      exact (mul_le_mul hm hA' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (abs_le.mp H).1
  have hLS : (1-δ/2)*S ≤ (2*p-1)*A+D := by
    have H := mul_le_mul_of_nonneg_right hB hS
    nlinarith only [hC,(abs_le.mp hD).1,H]
  have hF : 0 ≤ 1-δ/2 := by linarith only [hδ']
  have hQ : 1-δ ≤ (1-δ/2)^2 := by nlinarith only [sq_nonneg δ]
  calc
    _ ≤ ((1-δ/2)^2)*p₀*S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hp₀) hS
    _ = ((1-δ/2)*p₀)*((1-δ/2)*S) := by ring
    _ ≤ _ := mul_le_mul hP hLS (mul_nonneg hF hS) hp

/-- Once the uniform first-order moment errors are smaller than the
mean gap, distant actions cannot improve on the matched reference. -/
theorem R43_matched_action_far_budget (μ a c K K' V S E δ : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hδ : 0<δ) (hδ' : δ ≤ 1)
    (hd : δ ≤ |c-μ|) (hS : 0 ≤ S)
    (hM : μ-R36_farMeanBudget δ/2 ≤ actionMean a)
    (hK : |K-(V-(actionMean a-a)*S)| ≤ E)
    (hK' : |K'-(V-(actionMean c-a)*S)| ≤ E)
    (hE : 4*E ≤ R36_farMeanBudget δ*S) :
    K ≤ K' := by
  have hm := (R36_far_mean_uniform hμ hδ hδ' hd).2
  have H := mul_le_mul_of_nonneg_right
    (show R36_farMeanBudget δ/2 ≤ actionMean a-actionMean c by linarith only [hm,hM]) hS
  linarith only [H,hE,(abs_le.mp hK).2,(abs_le.mp hK').1]

#print axioms R43_action_shifted_square_uniform
#print axioms R43_matched_action_derivative_budget
#print axioms R43_matched_action_curvature_budget
#print axioms R43_matched_action_far_budget
end StrongMaximalEndpoint
