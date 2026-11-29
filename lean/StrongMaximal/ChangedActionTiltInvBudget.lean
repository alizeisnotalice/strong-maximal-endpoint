import StrongMaximal.ChangedActionTiltOuterUniform

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped Topology ContDiff

/-- Quantitative inversion of a third-order complex-valued jet. -/
theorem R41_inverse_jet_budget {h : ℝ→ℂ} {x m M : ℝ}
    (hc : ContDiffAt ℝ 3 h x) (hm : 0 < m) (hlow : m ≤ ‖h x‖) (hM : 0 ≤ M)
    (hup : ∀ j ≤ 3, ‖iteratedDeriv j h x‖ ≤ M) :
    ∀ j ≤ 3, ‖iteratedDeriv j (fun y => (h y)⁻¹) x‖ ≤
      (max 1 (8*M/m))^j / m := by
  let R := max 1 (8*M/m)
  let g := fun y => (h y)⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hzero : h x ≠ 0 := norm_pos_iff.mp (hm.trans_le hlow)
  have hg : ContDiffAt ℝ 3 g x := hc.inv hzero
  have e : h*g =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
    have hn : ∀ᶠ y in 𝓝 x, h y ≠ 0 := hc.continuousAt.eventually_ne hzero
    filter_upwards [hn] with y hy
    simp [g,hy]
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|j
    · simp only [iteratedDeriv_zero,g,norm_inv,pow_zero,one_div]
      exact inv_anti₀ hm hlow
    · have hjc : ((j+1:ℕ):WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
      have hz : iteratedDeriv (j+1) (h*g) x = 0 := by
        rw [e.iteratedDeriv_eq]
        have hj2 : j ≤ 2 := by omega
        interval_cases j <;> simp [iteratedDeriv_succ]
      rw [iteratedDeriv_mul (hc.of_le hjc) (hg.of_le hjc), Finset.sum_range_succ'] at hz
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero] at hz
      let T := fun i : ℕ => ((j+1).choose (i+1):ℂ) *
        iteratedDeriv (i+1) h x * iteratedDeriv (j+1-(i+1)) g x
      have he : h x * iteratedDeriv (j+1) g x = -(∑ i ∈ Finset.range (j+1), T i) := by
        change (∑ i ∈ Finset.range (j+1), T i) + h x*iteratedDeriv (j+1) g x = 0 at hz
        linear_combination hz
      have ht (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
          ‖T i‖ ≤ ((j+1).choose (i+1):ℝ)*M*(R^j/m) := by
        have hi' := Finset.mem_range.mp hi
        have hh := hup (i+1) (by omega)
        have hh' := ih (j+1-(i+1)) (by omega) (by omega)
        have hp : R^(j+1-(i+1)) ≤ R^j := pow_le_pow_right₀ hR (by omega)
        unfold T
        rw [norm_mul,norm_mul,Complex.norm_natCast]
        gcongr
        exact hh'.trans ((div_le_div_iff_of_pos_right hm).mpr hp)
      have hbin : ∑ i ∈ Finset.range (j+1), ((j+1).choose (i+1):ℝ) ≤ 8 := by
        have h := Nat.sum_range_choose (j+1)
        have h' : (∑ i ∈ Finset.range (j+2), ((j+1).choose i:ℝ)) = (2:ℝ)^(j+1) := by
          exact_mod_cast h
        rw [Finset.sum_range_succ'] at h'
        have htwo : (2:ℝ)^(j+1) ≤ 8 := by
          have hj2 : j ≤ 2 := by omega
          interval_cases j <;> norm_num
        simpa using (show (∑ i ∈ Finset.range (j+1), ((j+1).choose (i+1):ℝ)) ≤ 8 by
          simp only [Nat.choose_zero_right,Nat.cast_one] at h'
          linarith)
      have H := calc
        m * ‖iteratedDeriv (j+1) g x‖ ≤ ‖h x‖*‖iteratedDeriv (j+1) g x‖ :=
          mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
        _ = ‖∑ i ∈ Finset.range (j+1), T i‖ := by rw [← norm_mul, he, norm_neg]
        _ ≤ ∑ i ∈ Finset.range (j+1), ‖T i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (j+1), ((j+1).choose (i+1):ℝ)*M*(R^j/m) :=
          Finset.sum_le_sum ht
        _ ≤ 8*M*(R^j/m) := by
          rw [← Finset.sum_mul,← Finset.sum_mul]
          gcongr
        _ ≤ m*(R^(j+1)/m) := by
          have hRm := (div_le_iff₀ hm).mp (le_max_right (1:ℝ) (8*M/m))
          calc
            _ ≤ (R*m)*(R^j/m) :=
              mul_le_mul_of_nonneg_right hRm (by positivity)
            _ = m*(R^(j+1)/m) := by rw [pow_succ]; ring
      exact (mul_le_mul_iff_of_pos_left hm).mp H

#print axioms R41_inverse_jet_budget
end StrongMaximalEndpoint
