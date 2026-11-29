import StrongMaximal.ChangedActionR43MatchedActionComparison

namespace StrongMaximalEndpoint
open Set MeasureTheory

set_option maxHeartbeats 12500000 in
/-- All-action comparison for the actual linearized gap, with explicit
window-derivative and tail budgets. Near actions use sharp curvature
directly at a; for distant actions the uniform mean gap is enough. -/
theorem R43_actual_linear_gap_matched_all_actions
    (a ℓ α μ g r L ρ δ η ε q C B W : ℝ) (s : ℕ→ℝ) {N t : ℕ}
    (hN : 0<N) (ht : 2 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 3) (hμ : μ=1+Real.exp (-μ))
    (haL : a ≤ L) (hρ : 0<ρ) (hρ' : ρ ≤ 1)
    (hL₀ : 0 ≤ μ-ρ) (hL₁ : μ+ρ ≤ L) (haNear : a∈Icc (μ-ρ) (μ+ρ))
    (hδ : 0 ≤ δ) (hδ' : δ<1) (hη : 0<η) (hε : 0 ≤ ε) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hW : 0 ≤ W) :
    let G := R43_earlyLinearGap a ℓ α μ g s N t
    let K := fun c => ∫ z,G (r-z) ∂incrementLaw c
    let V := G (r-a)
    let S := deriv G (r-a)
    let D := deriv (deriv G) (r-a)
    let J := 8*C*R41_doobMomentPolyConst+W+
      8*R41_doobMomentPolyConst*(|V|+7*|S|+44*|D|)*Real.exp (-L/8)
    let E := J+6*|D|
    let b := actionMean a-a
    let ν := tiltedVariance a 0+b^2
    0<S →
    (∀ x∈Icc (r-L) r, DifferentiableAt ℝ G x) →
    (∀ x∈Icc (r-L) r, DifferentiableAt ℝ (deriv G) x ∧ |deriv (deriv G) x| ≤ B) →
    (∀ x∈Icc (r-L) r, ∃ d, HasDerivAt (deriv (deriv G)) d x ∧ |d| ≤ C) →
    (∀ c≥0, |∫ z in Ioi L,G (r-z) ∂incrementLaw c| ≤ W) →
    (∀ c∈Icc (μ-ρ) (μ+ρ), (1-δ/2)*actionP a ≤ actionP c ∧
      |c-actionMean c| *S+2*(E+6*B) ≤ (δ/2)*S) →
    μ-R36_farMeanBudget ρ/2 ≤ actionMean a → 4*E ≤ R36_farMeanBudget ρ*S →
    |b| *S+J ≤ ε*q*S →
    ∀ c≥0, K a-K c ≤
      (actionP a*(1+η)*ν^2/(8*(1-δ)))*(D^2/S)+
      (actionP a*(1+1/η)*ε^2/(2*(1-δ)))*(q^2*S) := by
  intro G K V S D J E b ν hS h₁ h₂ h₃ hTail hNear hMean hFar hDrift
  have hL : 0 ≤ L := ha.trans haL
  have hδ₁ : 0 < 1-δ := by linarith only [hδ']
  obtain ⟨hG,hLin⟩ := R43_early_linear_gap_regular a ℓ α μ g s ha hμ hN ht
  let F := fun z => G (r-z)
  have hF : Measurable F := hG.measurable.comp (by fun_prop)
  have hI (c : ℝ) (hc : 0 ≤ c) : Integrable F (incrementLaw c) :=
    R36_left_affine_increment_integrable hG (-(g-(μ-actionMean a))*(t:ℝ)/N) 0
      (fun x hx => by simpa only [zero_mul,add_zero] using hLin x hx) r c hc
  have hT (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ L) :
      |F z-V+S*(z-a)-(D/2)*(z-a)^2| ≤ C*|z-a|^3 := by
    have H := R43_window_weighted_cubic_taylor G (r:=r) (a:=a) (C:=C) (k:=0) (L:=L)
      ha haL hC le_rfl h₁ (fun x hx => (h₂ x hx).1)
      (fun x hx => by simpa only [mul_zero,zero_mul,Real.exp_zero,mul_one] using h₃ x hx) z hz hz'
    simpa only [mul_zero,zero_mul,Real.exp_zero,mul_one] using H
  have hJ₀ : 0 ≤ J := by unfold J; positivity [R41_doobMomentPolyConst_pos]
  have hE₀ : 0 ≤ E := by unfold E; positivity
  have hQuad (c : ℝ) (hc : 0 ≤ c) :
      |K c-(V-(actionMean c-a)*S+(tiltedVariance c 0+(actionMean c-a)^2)*D/2)| ≤ J := by
    have ha'' : |a| ≤ 5 := by rw [abs_of_nonneg ha]; linarith only [ha']
    exact R43_action_window_quadratic_moments F a c L V S D C W ha'' hc hL hC hF (hI c hc)
      hT (hTail c hc)
  have hAffine (c : ℝ) (hc : 0 ≤ c) : |K c-(V-(actionMean c-a)*S)| ≤ E := by
    have ⟨hlo,hhi⟩ := R43_action_shifted_square_uniform a c ha ha' hc
    have hb : |(tiltedVariance c 0+(actionMean c-a)^2)*D/2| ≤ 6*|D| := by
      rw [abs_div,abs_mul,abs_of_nonneg hlo,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      have H := mul_le_mul_of_nonneg_right hhi (abs_nonneg D)
      linarith only [H]
    have e : K c-(V-(actionMean c-a)*S)=
        (K c-(V-(actionMean c-a)*S+(tiltedVariance c 0+(actionMean c-a)^2)*D/2))+
        (tiltedVariance c 0+(actionMean c-a)^2)*D/2 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hQuad c hc) hb)
  have hK (c : ℝ) := (R43_actual_early_linear_gap_action_derivatives a ℓ α μ g s ha hμ hN ht r c).1
  have hX : |deriv K a-actionP a*ν*D/2| ≤ actionP a*ε*q*S := by
    have h := (hK a).deriv
    change deriv K a=actionP a*(K a-V) at h
    rw [h]
    exact R43_matched_action_derivative_budget (actionP a) (K a) V S D (tiltedVariance a 0) b J q ε
      (actionP_pos a).le hS.le hq hJ₀ hε (hQuad a ha) hDrift
  intro c hc
  by_cases hcn : c∈Icc (μ-ρ) (μ+ρ)
  · apply R43_matched_action_near_gain a c (μ-ρ) (μ+ρ) (actionP a) ν S D q ε η δ
      haNear hcn (actionP_pos a) hS hq hε hη hδ' (fun x _ => (hK x).differentiableAt) ?_ hX
    intro x hx
    have hx' : x∈Icc (μ-ρ) (μ+ρ) := ⟨hx.1.le,hx.2.le⟩
    have hx₀ : 0 ≤ x := hL₀.trans hx'.1
    have hxL : x ≤ L := hx'.2.trans hL₁
    have hxk : r-x∈Icc (r-L) r := ⟨sub_le_sub_left hxL _,sub_le_self _ hx₀⟩
    have hak : r-a∈Icc (r-L) r := ⟨sub_le_sub_left haL _,sub_le_self _ ha⟩
    have hdiff : |x-a| ≤ 2 := abs_le.mpr ⟨by linarith only [hx'.1,haNear.2,hρ'],
      by linarith only [hx'.2,haNear.1,hρ']⟩
    have hD' : |deriv G (r-x)-S| ≤ 2*B := by
      have H := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y hy => (h₂ y hy).1) (fun y hy => by rw [Real.norm_eq_abs]; exact (h₂ y hy).2)
        (convex_Icc (r-L) r) hak hxk
      simp only [Real.norm_eq_abs] at H
      rw [show r-x-(r-a)= -(x-a) by ring,abs_neg] at H
      exact H.trans ((mul_le_mul_of_nonneg_left hdiff hB).trans_eq (by ring))
    have hAffX : |G (r-x)-(V-S*(x-a))| ≤ 4*B := by
      have H := R43_window_weighted_taylor_first (F:=G) (D:=deriv G) (r:=r) (a:=a) (B:=B)
        (k:=0) (L:=L) ha haL hB le_rfl (fun y hy => (h₁ y hy).hasDerivAt)
        (fun y hy => ⟨_,(h₂ y hy).1.hasDerivAt,
          by simpa only [mul_zero,zero_mul,Real.exp_zero,mul_one] using (h₂ y hy).2⟩) x hx₀ hxL
      simp only [mul_zero,zero_mul,Real.exp_zero,mul_one] at H
      have H' := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      norm_num [sq_abs] at H'
      have e : G (r-x)-(V-S*(x-a))=G (r-x)-V+S*(x-a) := by ring
      rw [e]
      exact H.trans ((mul_le_mul_of_nonneg_left H' hB).trans_eq (by ring))
    have hA : |(K x-G (r-x))-(x-actionMean x)*S| ≤ E+4*B := by
      have e : (K x-G (r-x))-(x-actionMean x)*S=
          (K x-(V-(actionMean x-a)*S))-(G (r-x)-(V-S*(x-a))) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (hAffine x hx₀) hAffX)
    let e := (E+6*B)/S
    have he : 0 ≤ e := by unfold e; positivity
    have heS : e*S=E+6*B := by unfold e; rw [div_mul_cancel₀ _ hS.ne']
    obtain ⟨hP,hNearErr⟩ := hNear x hx'
    have hA' : |(K x-G (r-x))-(x-actionMean x)*S| ≤ e*S := by rw [heS]; linarith only [hA,hB]
    have hD'' : |deriv G (r-x)-S| ≤ e*S := by rw [heS]; linarith only [hD',hE₀,hB]
    have hB' : |x-actionMean x|+2*e ≤ δ/2 := by
      apply (le_of_mul_le_mul_right · hS)
      calc
        _ = |x-actionMean x| *S+2*(E+6*B) := by rw [add_mul,mul_assoc,heS]
        _ ≤ _ := hNearErr
    let A := K x-G (r-x)
    let u := actionP x*((2*actionP x-1)*A+deriv G (r-x))
    refine ⟨u,?_,?_⟩
    · exact (R43_actual_early_linear_gap_action_derivatives a ℓ α μ g s ha hμ hN ht r x).2 _
        (h₁ _ hxk).hasDerivAt
    · exact R43_matched_action_curvature_budget (actionP x) (actionP a) S A (deriv G (r-x))
        (x-actionMean x) δ e (actionP_pos x).le (actionP_pos a).le (actionP_le_one x) hS.le
        hδ hδ'.le he hP hA' hD'' hB'
  · have hdist : ρ ≤ |c-μ| := by
      by_contra hn
      have h := abs_lt.mp (lt_of_not_ge hn)
      exact hcn ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have H := R43_matched_action_far_budget μ a c (K a) (K c) V S E ρ
      hμ hρ hρ' hdist hS.le hMean (hAffine a ha) (hAffine c hc) hFar
    exact (sub_nonpos.mpr H).trans (by positivity [actionP_pos a])

#print axioms R43_actual_linear_gap_matched_all_actions
end StrongMaximalEndpoint
