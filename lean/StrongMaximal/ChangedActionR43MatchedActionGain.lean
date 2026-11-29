import StrongMaximal.ChangedActionR43KernelWindowMoments

namespace StrongMaximalEndpoint
open Set MeasureTheory

/-- Sharp centered quadratic gain around the matched reference action.
The coefficient of D²/S keeps the factor 1/8. -/
theorem R43_matched_action_young_gain (p V S D q ε η δ X : ℝ)
    (hp : 0<p) (hS : 0<S) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hη : 0<η) (hδ : δ<1)
    (hX : |X-p*V*D/2| ≤ p*ε*q*S) :
    X^2/(2*((1-δ)*p*S)) ≤
      (p*(1+η)*V^2/(8*(1-δ)))*(D^2/S)+
      (p*(1+1/η)*ε^2/(2*(1-δ)))*(q^2*S) := by
  let A := p*V*D/2
  let B := X-A
  have hY : (A+B)^2 ≤ (1+η)*A^2+(1+1/η)*B^2 := by
    have H : (A+B)^2*η ≤ ((1+η)*A^2+(1+1/η)*B^2)*η := by
      have HH : ((1+η)*A^2+(1+1/η)*B^2)*η-(A+B)^2*η=(η*A-B)^2 := by
        field_simp [hη.ne'] <;> ring
      nlinarith only [HH,sq_nonneg (η*A-B)]
    exact le_of_mul_le_mul_right H hη
  have hB : B^2 ≤ (p*ε*q*S)^2 := by
    rw [← sq_abs B]
    exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hL : 0 ≤ 1+1/η := by positivity
  have hD : 0<1-δ := by linarith only [hδ]
  have hsum : X^2 ≤ (1+η)*A^2+(1+1/η)*(p*ε*q*S)^2 := by
    have e : A+B=X := by unfold B; ring
    rw [e] at hY
    exact hY.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hL))
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  unfold A
  field_simp [hp.ne',hS.ne',hD.ne',hη.ne'] <;> ring

/-- Exact curvature and derivative localize the comparison directly to
the matched reference a; no existence of an optimizer is required. -/
theorem R43_matched_action_near_gain {K : ℝ→ℝ}
    (a c lo hi p V S D q ε η δ : ℝ)
    (ha : a∈Icc lo hi) (hc : c∈Icc lo hi)
    (hp : 0<p) (hS : 0<S) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hη : 0<η) (hδ : δ<1)
    (hK : ∀ x∈Icc lo hi, DifferentiableAt ℝ K x)
    (hK₂ : ∀ x∈Ioo lo hi, ∃ u, HasDerivAt (deriv K) u x ∧ (1-δ)*p*S ≤ u)
    (hX : |deriv K a-p*V*D/2| ≤ p*ε*q*S) :
    K a-K c ≤ (p*(1+η)*V^2/(8*(1-δ)))*(D^2/S)+
      (p*(1+1/η)*ε^2/(2*(1-δ)))*(q^2*S) := by
  let F := fun x => -K x
  let D₁ := fun x => -deriv K x
  let D₂ := fun x => -deriv (deriv K) x
  have h₁ (x : ℝ) (hx : x∈Icc lo hi) : HasDerivAt F (D₁ x) x :=
    (hK x hx).hasDerivAt.neg
  have h₂ (x : ℝ) (hx : x∈Ioo lo hi) :
      HasDerivAt D₁ (D₂ x) x ∧ D₂ x ≤ -((1-δ)*p*S) := by
    obtain ⟨u,hu,hu'⟩ := hK₂ x hx
    unfold D₁ D₂
    rw [hu.deriv]
    exact ⟨hu.neg,neg_le_neg hu'⟩
  have hδ' : 0<1-δ := by linarith only [hδ]
  have gain := R36_curvature_sharp_gain (F:=F) (D:=D₁) (E:=D₂)
    (m:=(1-δ)*p*S) ha hc (by positivity)
    h₁ (fun x hx => (h₂ x hx).1) (fun x hx => (h₂ x hx).2)
  have G : K a-K c ≤ (deriv K a)^2/(2*((1-δ)*p*S)) := by
    simpa only [F,D₁,neg_sub_neg,neg_sq] using gain
  exact G.trans (R43_matched_action_young_gain p V S D q ε η δ (deriv K a) hp hS hq hε hη hδ hX)

#print axioms R43_matched_action_young_gain
#print axioms R43_matched_action_near_gain
end StrongMaximalEndpoint
