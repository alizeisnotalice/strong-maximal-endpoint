import StrongMaximal.ChangedActionR43WindowActionBudget
import StrongMaximal.ChangedActionR43MatchedCoefficientSlack

namespace StrongMaximalEndpoint
open Set MeasureTheory

set_option maxHeartbeats 17500000 in
/-- Turn the actual common-coordinate window rates and true tail into a
single all-action loss constant. Only explicit scalar spend gates remain. -/
theorem R43_actual_window_to_action_loss
    (a ℓ α μ g r T q f σ d e C c₀ δ η εb ρ : ℝ) (s : ℕ→ℝ) {N t : ℕ}
    (hN : 0<N) (ht : 2 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hμ : μ=1+Real.exp (-μ)) (hT : 1 ≤ T) (hq : 0<q) (hq' : q ≤ 1)
    (hf : 0<f) (hSq : 1 ≤ T*q^2)
    (hσ : 0 ≤ σ) (hd : 0 ≤ d) (hH : σ+d ≤ 1)
    (hc₀ : 0<c₀) (hHQ : (4/3)*c₀*q ≤ σ+d)
    (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hC : 0 ≤ C) (hδ : 0<δ) (hδ' : δ<1) (hη : 0<η) (hεb : 0 ≤ εb)
    (hρ : 0<ρ) (hρ' : ρ ≤ 1) (hρ₀ : 0 ≤ μ-ρ)
    (HR : ∀ a c : ℝ, |a-μ| ≤ ρ → |c-μ| ≤ ρ →
      (1-δ/2)*actionP a ≤ actionP c ∧ |c-actionMean c| ≤ δ/4) :
    let G := R43_earlyLinearGap a ℓ α μ g s N t
    let K := fun c => ∫ z,G (r-z) ∂incrementLaw c
    let L := 128*Real.log T
    let P := R41_doobMomentPolyConst
    let E := 15200*P*q+(C+8*P*(10*C+1788))/(c₀*T^14)
    let m := (actionP a*(1+η)*(tiltedVariance a 0+(actionMean a-a)^2)^2/(8*(1-δ)))*
      (((1+2*e)^2/(1-2*e))*(σ+12*d))+(2*actionP a*(1+1/η)*(εb+E)^2/(1-δ))
    |a-μ| ≤ ρ → μ+ρ ≤ L → μ-R36_farMeanBudget ρ/2 ≤ actionMean a →
    |actionMean a-a|/q ≤ εb →
    8*(E+120)*q ≤ δ → 4*(E+60)*q ≤ R36_farMeanBudget ρ →
    (∀ x∈Icc (r-L) r, DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (deriv G) x ∧
      |deriv G x/f-(σ+3*d)| ≤ e*(σ+d) ∧
      |deriv (deriv G) x/(q*f)-(σ+6*d)| ≤ e*(σ+d) ∧
      (∃ Z, HasDerivAt (deriv (deriv G)) Z x ∧ |Z/(q^2*f)| ≤ 1400*(σ+d))) →
    (∀ z≥0, |G (r-z)| ≤ C*f*(T+z^2)) →
    (∀ c≥0, |∫ z in Ioi L,G (r-z) ∂incrementLaw c| ≤ C*T*f*Real.exp (-L/8)) →
    ∀ c≥0, K a-K c ≤ m*(f*q^2) := by
  intro G K L P E m haρ hρL hMean hb hspNear hspFar hJet hV hTail
  have hL : 0 ≤ L := by unfold L; positivity [Real.log_nonneg hT]
  have haR := abs_le.mp haρ
  have haNear : a∈Icc (μ-ρ) (μ+ρ) := ⟨by linarith only [haR.1],by linarith only [haR.2]⟩
  have haL : a ≤ L := haNear.2.trans hρL
  have hT₀ : 0<T := by linarith only [hT]
  have hH₀ : 0<σ+d := (by positivity : 0<(4/3:ℝ)*c₀*q).trans_le hHQ
  let S := deriv G (r-a)
  let D := deriv (deriv G) (r-a)
  let V := G (r-a)
  let W := C*T*f*Real.exp (-L/8)
  let A := 1900*q^2*S
  let B := 10*q*S
  let J := 8*A*P+W+8*P*(|V|+7*|S|+44*|D|)*Real.exp (-L/8)
  let H := J+6*|D|
  obtain ⟨hS,hSL,hSU,hD,hDD,h₁,h₂⟩ := R43_physical_window_jet_budgets G r L a f q σ d e
    ha haL hf hq hσ hd hH₀ he he' (fun x hx => (hJet x hx).2.2)
  have hSpos : 0<S := hS
  have hS₀ : c₀*f*q ≤ S := by
    have H' := mul_le_mul_of_nonneg_left hHQ (show 0 ≤ (3/4:ℝ)*f by positivity)
    nlinarith only [H',hSL]
  have hS₁ : S ≤ 4*f := hSU.trans (by
    have H' := mul_le_mul_of_nonneg_left hH (show 0 ≤ 4*f by positivity)
    linarith only [H'])
  have hD₁ : |D| ≤ 10*q*S := hD
  have hV' : |V| ≤ 10*C*T*f := by
    have H' := hV a ha
    have h₂ := pow_le_pow_left₀ ha ha' 2
    have H'' := mul_le_mul_of_nonneg_left (show T+a^2 ≤ 10*T by nlinarith only [hT,h₂])
      (show 0 ≤ C*f by positivity)
    exact H'.trans (H''.trans_eq (by ring))
  have hJ : J ≤ E*(q*S) := by
    have H' := R43_action_moment_budget_time T f q c₀ S V D C P hT hf hq hq' hSq hc₀
      hS₀ hS₁ hD₁ hV' hC R41_doobMomentPolyConst_pos.le
    exact H'.trans_eq (by unfold E; rw [div_div])
  have hE₀ : 0 ≤ E := by unfold E; positivity [R41_doobMomentPolyConst_pos]
  have hH₁ : H ≤ (E+60)*(q*S) := by
    have H' := mul_le_mul_of_nonneg_left hD₁ (show (0:ℝ)≤6 by norm_num)
    unfold H
    nlinarith only [hJ,H']
  have hH₂ : (H+6*B) ≤ (E+120)*(q*S) := by unfold B; nlinarith only [hH₁]
  have hHH (c : ℝ) (hc : c∈Icc (μ-ρ) (μ+ρ)) :
      (1-δ/2)*actionP a ≤ actionP c ∧ |c-actionMean c| *S+2*(H+6*B) ≤ (δ/2)*S := by
    have hcc : |c-μ| ≤ ρ := abs_le.mpr ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
    obtain ⟨hP,hM⟩ := HR a c haρ hcc
    have H' := mul_le_mul_of_nonneg_right hspNear hSpos.le
    have H'' := mul_le_mul_of_nonneg_right hM hSpos.le
    exact ⟨hP,by nlinarith only [hH₂,H',H'']⟩
  have hFar : 4*H ≤ R36_farMeanBudget ρ*S := by
    have H' := mul_le_mul_of_nonneg_right hspFar hSpos.le
    nlinarith only [hH₁,H']
  have hDrift : |actionMean a-a| *S+J ≤ (εb+E)*q*S := by
    have H' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).1 hb) hSpos.le
    nlinarith only [H',hJ]
  have Hloss := R43_actual_linear_gap_matched_all_actions a ℓ α μ g r L ρ δ η (εb+E) q A B W s
    hN ht ha ha' hμ haL hρ hρ' hρ₀ hρL haNear hδ.le hδ' hη (by positivity) hq.le
    (by positivity) (by positivity) (by positivity) hS
    (fun x hx => (hJet x hx).1) (fun x hx => ⟨(hJet x hx).2.1,h₁ x hx⟩) h₂ hTail
    hHH hMean hFar hDrift
  intro c hc
  have H := Hloss c hc
  let ν := tiltedVariance a 0+(actionMean a-a)^2
  let M := actionP a*(1+η)*ν^2/(8*(1-δ))
  let E' := actionP a*(1+1/η)*(εb+E)^2/(2*(1-δ))
  let R := ((1+2*e)^2/(1-2*e))*(σ+12*d)
  have hδ₀ : 0 < 1-δ := by linarith only [hδ']
  have hE' : 0 ≤ E' := by unfold E'; positivity [actionP_pos a]
  have hM : 0 ≤ M := by unfold M; positivity [actionP_pos a]
  have H₁ := mul_le_mul_of_nonneg_left hDD hM
  have H₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS₁ (show 0 ≤ q^2 by positivity)) hE'
  have HH : K a-K c ≤ M*(D^2/S)+E'*(q^2*S) := H
  refine HH.trans ((add_le_add H₁ H₂).trans_eq ?_)
  dsimp [m,M,E',R,ν]
  have hE₂ : 0<1-2*e := by linarith only [he']
  field_simp [hδ₀.ne',hE₂.ne',hη.ne'] <;> ring

#print axioms R43_actual_window_to_action_loss
end StrongMaximalEndpoint
