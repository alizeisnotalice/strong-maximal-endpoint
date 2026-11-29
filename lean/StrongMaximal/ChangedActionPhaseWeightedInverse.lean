import StrongMaximal.ChangedActionPhaseWeightedJet

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped Topology ContDiff

theorem R41_weighted_inverse_jet_budget {h : ℝ→ℝ} {x θ m M : ℝ}
    (hc : ContDiffAt ℝ 3 h x) (hθ : 0 ≤ θ) (hm : 0 < m) (hlow : m ≤ |h x|) (hM : 0 ≤ M)
    (hup : ∀ j ≤ 3, θ^j*|iteratedDeriv j h x| ≤ M) :
    ∀ j ≤ 3, θ^j*|iteratedDeriv j (fun y => (h y)⁻¹) x| ≤ (max 1 (8*M/m))^j/m := by
  let R := max 1 (8*M/m)
  let g := fun y => (h y)⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hzero : h x ≠ 0 := abs_pos.mp (hm.trans_le hlow)
  have hg : ContDiffAt ℝ 3 g x := hc.inv hzero
  have e : h*g =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    have hn : ∀ᶠ y in 𝓝 x, h y ≠ 0 := hc.continuousAt.eventually_ne hzero
    filter_upwards [hn] with y hy
    simp [g,hy]
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|j
    · simp only [iteratedDeriv_zero,abs_inv,pow_zero,one_mul,one_div]
      exact inv_anti₀ hm hlow
    · have hjc : ((j+1:ℕ):WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
      have j2 : j ≤ 2 := by omega
      have hz : iteratedDeriv (j+1) (h*g) x = 0 := by
        rw [e.iteratedDeriv_eq]
        interval_cases j <;> simp [iteratedDeriv_succ]
      rw [iteratedDeriv_mul (hc.of_le hjc) (hg.of_le hjc),Finset.sum_range_succ'] at hz
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero] at hz
      let T := fun i : ℕ => ((j+1).choose (i+1):ℝ) *
        iteratedDeriv (i+1) h x * iteratedDeriv (j+1-(i+1)) g x
      have he : h x * iteratedDeriv (j+1) g x = -(∑ i ∈ Finset.range (j+1), T i) := by
        change (∑ i ∈ Finset.range (j+1), T i) + h x*iteratedDeriv (j+1) g x = 0 at hz
        linear_combination hz
      have ht (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
          θ^(j+1)*|T i| ≤ ((j+1).choose (i+1):ℝ)*M*(R^j/m) := by
        have hi' := Finset.mem_range.mp hi
        have hh := hup (i+1) (by omega)
        have hh' := ih (j+1-(i+1)) (by omega) (by omega)
        have hp : R^(j+1-(i+1)) ≤ R^j := pow_le_pow_right₀ hR (by omega)
        have hc : 0 ≤ ((j+1).choose (i+1):ℝ) := by positivity
        unfold T
        rw [abs_mul,abs_mul,abs_of_nonneg hc]
        have eh : j+1=i+1+(j+1-(i+1)) := by omega
        have eθ : θ^(j+1)=θ^(i+1)*θ^(j+1-(i+1)) := by rw [← pow_add,← eh]
        rw [eθ]
        have H := mul_le_mul hh (hh'.trans ((div_le_div_iff_of_pos_right hm).mpr hp))
          (by positivity : 0 ≤ θ^(j+1-(i+1))*|iteratedDeriv (j+1-(i+1)) g x|) hM
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left H hc).trans_eq (by ring))
      have hbin : ∑ i ∈ Finset.range (j+1), ((j+1).choose (i+1):ℝ) ≤ 8 := by
        have h := Nat.sum_range_choose (j+1)
        have h' : (∑ i ∈ Finset.range (j+2), ((j+1).choose i:ℝ)) = (2:ℝ)^(j+1) := by exact_mod_cast h
        rw [Finset.sum_range_succ'] at h'
        have htwo : (2:ℝ)^(j+1) ≤ 8 := by interval_cases j <;> norm_num
        simp only [Nat.choose_zero_right,Nat.cast_one] at h'
        linarith
      have H := calc
        m * (θ^(j+1)*|iteratedDeriv (j+1) g x|) ≤ |h x| *(θ^(j+1)*|iteratedDeriv (j+1) g x|) :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
        _ = θ^(j+1)*|∑ i ∈ Finset.range (j+1), T i| := by
          rw [show |h x| *(θ^(j+1)*|iteratedDeriv (j+1) g x|) = θ^(j+1)*|h x*iteratedDeriv (j+1) g x| by rw [abs_mul]; ring,he,abs_neg]
        _ ≤ ∑ i ∈ Finset.range (j+1), θ^(j+1)*|T i| := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hθ _)
        _ ≤ ∑ i ∈ Finset.range (j+1), ((j+1).choose (i+1):ℝ)*M*(R^j/m) := Finset.sum_le_sum ht
        _ ≤ 8*M*(R^j/m) := by rw [← Finset.sum_mul,← Finset.sum_mul]; gcongr
        _ ≤ m*(R^(j+1)/m) := by
          have hRm := (div_le_iff₀ hm).mp (le_max_right (1:ℝ) (8*M/m))
          exact (mul_le_mul_of_nonneg_right hRm (by positivity : 0 ≤ R^j/m)).trans_eq
            (by rw [pow_succ]; ring)
      exact (mul_le_mul_iff_of_pos_left hm).mp H

#print axioms R41_weighted_inverse_jet_budget
end StrongMaximalEndpoint
