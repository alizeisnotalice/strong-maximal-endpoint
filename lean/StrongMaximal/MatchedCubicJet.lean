import StrongMaximal.MatchedCumulantRemainder

namespace StrongMaximalEndpoint

private theorem pq_abs_le (a : ℝ) : |actionP a*(1-actionP a)| ≤ 1 := by
  have h0 : 0 ≤ 1-actionP a := sub_nonneg.mpr (actionP_le_one a)
  rw [abs_of_nonneg (mul_nonneg (actionP_pos a).le h0)]
  exact (mul_le_mul_of_nonneg_right (actionP_le_one a) h0).trans (by linarith [actionP_pos a])

private theorem centered_p_abs_le (a : ℝ) : |1-2*actionP a| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [actionP_pos a, actionP_le_one a]

/-- Finite third cumulant Lipschitz bound on [μ−1,μ+1]. -/
theorem actionThird_local_lipschitz {μ a : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (ha : |a-μ| ≤ 1) :
    |actionThird a-actionThird μ| ≤ 181* |a-μ| := by
  let f : ℝ → ℝ := fun x => actionP x*(1-actionP x)
  let g : ℝ → ℝ := fun x => 1-2*actionP x
  let h := |a-μ|
  have hμ0 : 0 ≤ μ := by linarith [Real.exp_pos (-μ)]
  have hμ2 : |μ| ≤ 2 := by
    rw [abs_of_nonneg hμ0]
    have HH := Real.exp_le_exp.mpr (show -μ ≤ 0 by linarith)
    rw [Real.exp_zero] at HH
    linarith
  have ha3 : |a| ≤ 3 := by
    have hh := abs_add_le (a-μ) μ
    rw [sub_add_cancel] at hh
    linarith
  have hf : |f a-f μ| ≤ 2*h := by
    have he : f a-f μ = (actionP a-actionP μ)*(1-actionP a-actionP μ) := by
      dsimp [f]
      ring
    have hc : |1-actionP a-actionP μ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [actionP_pos a,actionP_pos μ,actionP_le_one a,actionP_le_one μ]
    rw [he, abs_mul]
    exact (mul_le_mul (actionP_local_lipschitz ha) hc (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hg : |g a-g μ| ≤ 4*h := by
    rw [show g a-g μ = -2*(actionP a-actionP μ) by dsimp [g]; ring, abs_mul]
    rw [show |(-2:ℝ)|=2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (actionP_local_lipschitz ha) (by norm_num)).trans_eq (by ring)
  have hfg : |f a*g a-f μ*g μ| ≤ 6*h := by
    rw [show f a*g a-f μ*g μ = (f a-f μ)*g a+f μ*(g a-g μ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hf' := mul_le_mul hf (centered_p_abs_le a) (abs_nonneg _) (by positivity)
    have hg' := mul_le_mul (pq_abs_le μ) hg (abs_nonneg _) zero_le_one
    change |f a-f μ| * |g a|+|f μ| * |g a-g μ| ≤ 6*h
    change |f a-f μ| * |g a| ≤ 2*h*1 at hf'
    change |f μ| * |g a-g μ| ≤ 1*(4*h) at hg'
    linarith
  have haCub : |a^3| ≤ 27 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg a) ha3 3).trans (by norm_num)
  have hdiff : |a^3-μ^3| ≤ 19*h := by
    rw [show a^3-μ^3 = (a-μ)*(a^2+a*μ+μ^2) by ring, abs_mul]
    have h1 := pow_le_pow_left₀ (abs_nonneg a) ha3 2
    have h2 := pow_le_pow_left₀ (abs_nonneg μ) hμ2 2
    have h3 := mul_le_mul ha3 hμ2 (abs_nonneg μ) (by norm_num)
    have ht : |a^2+a*μ+μ^2| ≤ 19 := by
      refine (abs_add_le (a^2+a*μ) (μ^2)).trans ?_
      refine (add_le_add (abs_add_le (a^2) (a*μ)) (le_refl |μ^2|)).trans ?_
      rw [abs_pow, abs_mul, abs_pow]
      norm_num at h1 h2 h3
      simp only [sq_abs]
      linarith only [h1,h2,h3]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (mul_comm _ _)
  rw [show actionThird a-actionThird μ =
      a^3*(f a*g a-f μ*g μ)+(a^3-μ^3)*(f μ*g μ) by
    unfold actionThird; dsimp [f,g]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul haCub hfg (abs_nonneg _) (by norm_num)
  have h2 : |f μ*g μ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (pq_abs_le μ) (centered_p_abs_le μ) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have h3 := mul_le_mul hdiff h2 (abs_nonneg _) (by positivity)
  linarith only [h1,h3]

#print axioms actionThird_local_lipschitz

noncomputable def logMGFCubicJet (a η : ℝ) : ℝ :=
  actionMean a * η + actionVariance a * η^2/2 + actionThird a * η^3/6

/-- R41 (17), finite uniform estimate for the actual cubic jet only.
It intentionally excludes the analytic log-MGF-minus-jet remainder. -/
theorem logMGFCubicJet_matched_quartic {μ u v η : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (hη : 0 ≤ η)
    (hu : |u| * η ≤ 1) (hv : |v| * η ≤ 1) :
    logMGFCubicJet (μ+v*η) η - logMGFCubicJet (μ+u*η) η -
      actionP μ/8*(μ-2*u)^2*η^3 ≤
      -actionP μ/8*(μ-2*v)^2*η^3 +
      ((11/9:ℝ)*(|u|^3+|v|^3)+45*(u^2+v^2)+(181/6:ℝ)*(|u|+|v|))*η^4 := by
  let a := μ+u*η
  let c := μ+v*η
  let A := actionVariance a-μ-(μ-1)*(a-μ)
  let B := actionVariance c-μ-(μ-1)*(c-μ)
  let C := actionThird a-actionThird μ
  let D := actionThird c-actionThird μ
  have ha0 : a-μ=u*η := by dsimp [a]; ring
  have hc0 : c-μ=v*η := by dsimp [c]; ring
  have ha : |a-μ| ≤ 1 := by rw [ha0, abs_mul, abs_of_nonneg hη]; exact hu
  have hc : |c-μ| ≤ 1 := by rw [hc0, abs_mul, abs_of_nonneg hη]; exact hv
  have hM := (abs_le.mp (actionMean_scaled_quartic hμ hη hu hv)).2
  have hA : |A| ≤ 90*(u*η)^2 := by
    rw [← ha0]
    exact actionVariance_linear_remainder hμ ha
  have hB : |B| ≤ 90*(v*η)^2 := by
    rw [← hc0]
    exact actionVariance_linear_remainder hμ hc
  have hC : |C| ≤ 181*(|u| * η) := by
    rw [← abs_of_nonneg hη, ← abs_mul, ← ha0]
    exact actionThird_local_lipschitz hμ ha
  have hD : |D| ≤ 181*(|v| * η) := by
    rw [← abs_of_nonneg hη, ← abs_mul, ← hc0]
    exact actionThird_local_lipschitz hμ hc
  have hV : (B-A)*(η^2/2) ≤ 45*(u^2+v^2)*η^4 := by
    exact (mul_le_mul_of_nonneg_right ((le_abs_self (B-A)).trans
      ((abs_sub _ _).trans (add_le_add hB hA))) (by positivity)).trans_eq (by ring)
  have hK : (D-C)*(η^3/6) ≤ (181/6:ℝ)*(|u|+|v|)*η^4 := by
    exact (mul_le_mul_of_nonneg_right ((le_abs_self (D-C)).trans
      ((abs_sub _ _).trans (add_le_add hD hC))) (by positivity)).trans_eq (by ring)
  have hp : μ*actionP μ = μ-1 := by
    rw [actionP_mu hμ]
    field_simp [show μ ≠ 0 by linarith [Real.exp_pos (-μ)]]
  have hS := congrArg (fun x : ℝ => x*η^3) (matchedTilt_cubic_identity μ u v)
  change logMGFCubicJet c η - logMGFCubicJet a η -
      actionP μ/8*(μ-2*u)^2*η^3 ≤ _
  calc
    _ = (η*(actionMean c-actionMean a)+actionP μ/2*(v^2-u^2)*η^3) +
        (B-A)*(η^2/2) +(D-C)*(η^3/6) - actionP μ/8*(μ-2*v)^2*η^3 := by
      unfold logMGFCubicJet
      dsimp only [A,B,C,D]
      rw [ha0,hc0]
      linear_combination -hS - ((v-u)/2*η^3)*hp
    _ ≤ _ := by
      change η*(actionMean c-actionMean a)+actionP μ/2*(v^2-u^2)*η^3 ≤ _ at hM
      linarith only [hM,hV,hK]

#print axioms logMGFCubicJet_matched_quartic
end StrongMaximalEndpoint
