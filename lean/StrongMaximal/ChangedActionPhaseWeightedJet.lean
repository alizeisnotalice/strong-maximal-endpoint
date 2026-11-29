import StrongMaximal.ChangedActionMillsSmooth
import StrongMaximal.ChangedActionPhaseGlobalEnvelope

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped ContDiff Topology

/-- Weighted Leibniz estimate preserving the tilt scale across every term. -/
theorem R41_weighted_jet_mul_budget {f g : ℝ→ℝ} {x θ A B : ℝ} (j : ℕ)
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x)
    (hθ : 0≤θ) (hA : 0≤A) (_hB : 0≤B)
    (hAf : ∀ i≤j, θ^i*|iteratedDeriv i f x| ≤ A)
    (hBg : ∀ i≤j, θ^i*|iteratedDeriv i g x| ≤ B) :
    θ^j*|iteratedDeriv j (f*g) x| ≤ (2:ℝ)^j*A*B := by
  rw [iteratedDeriv_mul hf hg,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hθ _)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have C : ((j.choose i:ℕ):ℝ) ≥ 0 := by positivity
      have H := mul_le_mul (hAf i hi') (hBg (j-i) (Nat.sub_le _ _))
        (by positivity : 0≤ θ^(j-i)*|iteratedDeriv (j-i) g x|) hA
      have h : θ^j = θ^i*θ^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hi']
      rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg C,h]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left H C).trans_eq (by ring))
    _ = (2:ℝ)^j*A*B := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl

#print axioms R41_weighted_jet_mul_budget
end StrongMaximalEndpoint
