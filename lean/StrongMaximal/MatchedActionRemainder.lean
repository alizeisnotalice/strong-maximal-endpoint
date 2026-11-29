import StrongMaximal.MatchedActionGeometry

namespace StrongMaximalEndpoint

theorem actionP_le_one (a : ℝ) : actionP a ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])

theorem actionP_sub_exact (a b : ℝ) :
    actionP a-actionP b = actionP a*(1-actionP b)*(1-Real.exp (a-b)) := by
  have ha : 1+Real.exp a ≠ 0 := by positivity
  have hb : 1+Real.exp b ≠ 0 := by positivity
  have he : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  rw [Real.exp_sub]
  unfold actionP
  field_simp [ha,hb,he]
  <;> ring

theorem actionP_local_lipschitz {a b : ℝ} (hab : |a-b| ≤ 1) :
    |actionP a-actionP b| ≤ 2*|a-b| := by
  rw [actionP_sub_exact, abs_mul, abs_mul, abs_of_pos (actionP_pos a),
    abs_of_nonneg (sub_nonneg.mpr (actionP_le_one b))]
  have hA : 0 ≤ actionP a*(1-actionP b) := by
    exact mul_nonneg (actionP_pos a).le (sub_nonneg.mpr (actionP_le_one b))
  have hB : actionP a*(1-actionP b) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (actionP_le_one a)
      (sub_nonneg.mpr (actionP_le_one b))
    nlinarith [actionP_pos b]
  have hE := Real.abs_exp_sub_one_le hab
  rw [abs_sub_comm] at hE
  exact (mul_le_mul_of_nonneg_left hE hA).trans (by
    simpa using mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2*|a-b|))

theorem actionMean_loss_exact {μ a : ℝ} (hμ : μ = 1+Real.exp (-μ)) :
    μ-actionMean a = actionP a*(Real.exp (a-μ)-1-(a-μ)) := by
  have hD : 1+Real.exp a ≠ 0 := by positivity
  have he : Real.exp (-μ) = μ-1 := by linarith
  rw [sub_eq_add_neg a μ, Real.exp_add, he]
  unfold actionMean actionP
  field_simp [hD]
  <;> ring

/-- Literal finite mean loss estimate for the manuscript's matched-action
geometry: exact α=1/2 quadratic with an explicit cubic constant 11/9,
uniform on [μ−1,μ+1]. -/
theorem actionMean_quadratic_remainder {μ a : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (ha : |a-μ| ≤ 1) :
    |μ-actionMean a - actionP μ/2*(a-μ)^2| ≤ (11/9:ℝ)*|a-μ|^3 := by
  let h := a-μ
  have ht := Real.exp_bound (n:=3) ha (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at ht
  norm_num at ht
  have ht' : |Real.exp h-1-h-h^2/2| ≤ |h|^3*(2/9:ℝ) := by
    convert ht using 2 <;> ring
  have hp := actionP_local_lipschitz ha
  have he : μ-actionMean a - actionP μ/2*h^2 =
      actionP a*(Real.exp h-1-h-h^2/2)+(actionP a-actionP μ)*(h^2/2) := by
    rw [actionMean_loss_exact hμ]
    dsimp [h]
    ring
  change |μ-actionMean a - actionP μ/2*h^2| ≤ _
  rw [he]
  calc
    _ ≤ |actionP a*(Real.exp h-1-h-h^2/2)| +
        |(actionP a-actionP μ)*(h^2/2)| := abs_add_le _ _
    _ ≤ 1*(|h|^3*(2/9:ℝ)) + (2*|h|)*(h^2/2) := by
      rw [abs_mul, abs_mul, abs_of_pos (actionP_pos a), abs_of_nonneg (by positivity : 0 ≤ h^2/2)]
      exact add_le_add (mul_le_mul (actionP_le_one a) ht' (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hp (by positivity))
    _ = _ := by rw [← sq_abs h]; change _ = (11/9:ℝ)*|h|^3; ring

/-- Difference of the true means on the paper's scaled action band
a=μ+uη, c=μ+vη. After multiplication by η the error is quartic.
This is the mean contribution to R41(17), not the entire log-MGF. -/
theorem actionMean_scaled_quartic {μ u v η : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (hη : 0 ≤ η)
    (hu : |u| *η ≤ 1) (hv : |v| *η ≤ 1) :
    |η*(actionMean (μ+v*η)-actionMean (μ+u*η)) +
      actionP μ/2*(v^2-u^2)*η^3| ≤
      (11/9:ℝ)*(|u|^3+|v|^3)*η^4 := by
  let A := μ-actionMean (μ+u*η) - actionP μ/2*(u*η)^2
  let B := μ-actionMean (μ+v*η) - actionP μ/2*(v*η)^2
  have hu' : |μ+u*η-μ| ≤ 1 := by
    rw [show μ+u*η-μ=u*η by ring, abs_mul, abs_of_nonneg hη]
    exact hu
  have hv' : |μ+v*η-μ| ≤ 1 := by
    rw [show μ+v*η-μ=v*η by ring, abs_mul, abs_of_nonneg hη]
    exact hv
  have hA := actionMean_quadratic_remainder hμ hu'
  have hB := actionMean_quadratic_remainder hμ hv'
  rw [show μ+u*η-μ=u*η by ring, abs_mul, abs_of_nonneg hη] at hA
  rw [show μ+v*η-μ=v*η by ring, abs_mul, abs_of_nonneg hη] at hB
  rw [show η*(actionMean (μ+v*η)-actionMean (μ+u*η)) +
      actionP μ/2*(v^2-u^2)*η^3 = η*(A-B) by dsimp [A,B]; ring,
      abs_mul, abs_of_nonneg hη]
  calc
    _ ≤ η*(|A|+|B|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hη
    _ ≤ η*((11/9:ℝ)*(|u| *η)^3+(11/9:ℝ)*(|v| *η)^3) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) hη
    _ = _ := by ring

#print axioms actionP_local_lipschitz
#print axioms actionMean_loss_exact
#print axioms actionMean_quadratic_remainder
#print axioms actionMean_scaled_quartic
end StrongMaximalEndpoint
