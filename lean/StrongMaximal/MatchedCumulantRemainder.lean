import StrongMaximal.MatchedActionRemainder

namespace StrongMaximalEndpoint

theorem actionP_quadratic {a b : ℝ} (hab : |a-b| ≤ 1) :
    |actionP a-actionP b+actionP b*(1-actionP b)*(a-b)| ≤ 3*(a-b)^2 := by
  let h := a-b
  let P := actionP b
  let Q := 1-P
  have hp := actionP_local_lipschitz hab
  have hq : 0 ≤ Q := sub_nonneg.mpr (actionP_le_one b)
  have hq1 : Q ≤ 1 := by dsimp [Q,P]; linarith [actionP_pos b]
  have ha := actionP_pos a
  have hA : 0 ≤ actionP a*Q := mul_nonneg ha.le hq
  have hA1 : actionP a*Q ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hq1 ha.le).trans (by simpa using actionP_le_one a)
  have he : actionP a-P+P*Q*h =
      -(actionP a*Q)*(Real.exp h-1-h) - (actionP a-P)*Q*h := by
    have hh : actionP a-P = actionP a*Q*(1-Real.exp h) := actionP_sub_exact a b
    linear_combination hh
  change |actionP a-P+P*Q*h| ≤ _
  rw [he]
  calc
    _ ≤ |-(actionP a*Q)*(Real.exp h-1-h)|+|(actionP a-P)*Q*h| := abs_sub _ _
    _ ≤ 1*h^2+(2* |h|)*1* |h| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hA, abs_mul, abs_mul, abs_of_nonneg hq]
      exact add_le_add (mul_le_mul hA1 (Real.abs_exp_sub_one_sub_id_le hab)
        (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_right (mul_le_mul hp hq1 hq (by positivity)) (abs_nonneg h))
    _ = _ := by rw [show (2* |h|)*1* |h| = 2* |h|^2 by ring, sq_abs]; ring

noncomputable def actionThird (a : ℝ) : ℝ :=
  2+a^3*actionP a*(1-actionP a)*(1-2*actionP a)

private theorem mu_bounds {μ : ℝ} (hμ : μ = 1+Real.exp (-μ)) : 0 ≤ μ ∧ μ ≤ 2 := by
  have h0 : 0 ≤ μ := by linarith [Real.exp_pos (-μ)]
  have h1 : Real.exp (-μ) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith
  exact ⟨h0, by linarith⟩

private theorem unit_pq (a : ℝ) :
    0 ≤ actionP a*(1-actionP a) ∧ actionP a*(1-actionP a) ≤ 1 := by
  have hp := (actionP_pos a).le
  have hp1 := actionP_le_one a
  have hq : 0 ≤ 1-actionP a := by linarith
  refine ⟨mul_nonneg hp hq, ?_⟩
  exact (mul_le_mul_of_nonneg_right hp1 hq).trans (by linarith)

private theorem unit_centered_p (a : ℝ) : |1-2*actionP a| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [actionP_pos a, actionP_le_one a]

set_option maxHeartbeats 250000 in
/-- The ν part of the actual Taylor jet, with explicit constant 90
on the whole published scaled-action compact interval. -/
theorem actionVariance_linear_remainder {μ a : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (ha : |a-μ| ≤ 1) :
    |actionVariance a-μ-(μ-1)*(a-μ)| ≤ 90*(a-μ)^2 := by
  let h := a-μ
  let P := actionP μ
  let Q := 1-P
  let D := actionP a-P
  let E := D+P*Q*h
  have hb := mu_bounds hμ
  have hP : μ*P = μ-1 := by
    dsimp [P]
    rw [actionP_mu hμ]
    field_simp [show μ ≠ 0 by linarith [Real.exp_pos (-μ)]]
  have hQ : μ*Q = 1 := by dsimp [Q]; nlinarith
  have hM : |μ| ≤ 2 := (abs_of_nonneg hb.1).trans_le hb.2
  have ha3 : |a| ≤ 3 := by
    have hh := abs_add_le (a-μ) μ
    rw [sub_add_cancel] at hh
    linarith
  have hD : |D| ≤ 2* |h| := actionP_local_lipschitz ha
  have hE : |E| ≤ 3*h^2 := actionP_quadratic ha
  have he : actionVariance a-μ-(μ-1)*h =
      h^2*(P*Q) + a^2*((1-2*P)*E-D^2)
        - h^2*(a+μ)*(1-2*P)*(P*Q) := by
    unfold actionVariance
    -- Make the zero and first coefficients explicit before the whole expression.
    have h0 : 1+μ^2*(P*Q)=μ := by
      calc
        _ = 1+(μ*P)*(μ*Q) := by ring
        _ = _ := by rw [hP,hQ]; ring
    have h1 : 2*μ*(P*Q)-μ^2*(1-2*P)*(P*Q)=μ-1 := by
      calc
        _ = (μ*Q)*(2*P-(μ*P)*(1-2*P)) := by ring
        _ = _ := by rw [hQ]; linear_combination -2*P*hQ + hP
    dsimp only [h,P,Q,D,E] at h0 h1 ⊢
    linear_combination h0 + (a-μ)*h1
  change |actionVariance a-μ-(μ-1)*h| ≤ _
  rw [he]
  have hq : |P*Q| ≤ 1 := by
    rw [abs_of_nonneg (unit_pq μ).1]
    exact (unit_pq μ).2
  have hc : |1-2*P| ≤ 1 := unit_centered_p μ
  have hd2 : |D^2| ≤ 4*h^2 := by
    rw [abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg D) hD 2
    rw [mul_pow] at hh
    simp only [sq_abs] at hh ⊢
    norm_num at hh
    exact hh
  have hx : |(1-2*P)*E-D^2| ≤ 7*h^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul hc hE (abs_nonneg E) zero_le_one
    linarith only [hh,hd2]
  have hs : |a+μ| ≤ 5 := by linarith [abs_add_le a μ]
  have ha2 : |a^2| ≤ 9 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg a) ha3 2).trans (by norm_num)
  have hh2 : |h^2| = h^2 := abs_of_nonneg (sq_nonneg h)
  have T1 : |h^2*(P*Q)| ≤ h^2 := by
    rw [abs_mul, hh2]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg h)).trans_eq (mul_one _)
  have T2 : |a^2*((1-2*P)*E-D^2)| ≤ 63*h^2 := by
    rw [abs_mul]
    exact (mul_le_mul ha2 hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring)
  have T3 : |h^2*(a+μ)*(1-2*P)*(P*Q)| ≤ h^2*5 := by
    rw [abs_mul _ (P*Q), abs_mul _ (1-2*P), abs_mul _ (a+μ), hh2]
    have T31 : h^2* |a+μ| ≤ h^2*5 := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
    have T32 : h^2* |a+μ| * |1-2*P| ≤ h^2*5 :=
      (mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg h) (abs_nonneg _))).trans
        (by rw [mul_one]; exact T31)
    exact (mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (sq_nonneg h) (abs_nonneg _)) (abs_nonneg _))).trans
        (by rw [mul_one]; exact T32)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le (h^2*(P*Q)) (a^2*((1-2*P)*E-D^2))) (le_refl |h^2*(a+μ)*(1-2*P)*(P*Q)|)).trans ?_
  linarith only [T1,T2,T3,sq_nonneg h]

#print axioms actionP_quadratic
#print axioms actionVariance_linear_remainder
end StrongMaximalEndpoint
