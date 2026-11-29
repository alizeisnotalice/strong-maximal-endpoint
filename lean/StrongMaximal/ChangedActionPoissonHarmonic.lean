import StrongMaximal.ChangedActionPoissonGammaWeights

open scoped BigOperators
namespace StrongMaximalEndpoint

/-- A density-weighted exchangeable bridge calculation. A and B are the
one-coordinate second and distinct-pair mixed moment densities. This is
algebra after exchangeability, independent of a conditional-law choice. -/
theorem R36_partial_sum_moment_scalar {n j r ℓ f A B : ℝ} (hn : n ≠ 0) (hj : j ≠ 0)
    (hT : n*A+n*(n-1)*B = r^2*f) :
    (j*A+j*(j-1)*B - 2*j*ℓ*(j*r/n*f) + (j*ℓ)^2*f)/j^2 =
      f*(r/n-ℓ)^2 + (n*(A-B)/n)*(1/j-1/n) := by
  field_simp [hn,hj]
  linear_combination j*hT

noncomputable def R36_harmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)

theorem R36_harmonic_sum_centering {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (1/((i:ℝ)+1)-1/(n:ℝ)) =
      R36_harmonic n-1 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [R36_harmonic, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  field_simp [hn']

/-- The summation yielding Hₙ−1 in R36 (4), before dividing by any density. -/
theorem R36_poisson_harmonic_sum {n : ℕ} (hn : 0 < n) (β f d A : ℝ) :
    ∑ i ∈ Finset.range n, β*(f*d^2+A*(1/((i:ℝ)+1)-1/(n:ℝ))) =
      β*((n:ℝ)*f*d^2+A*(R36_harmonic n-1)) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum (Finset.range n) _ A, R36_harmonic_sum_centering hn]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

#print axioms R36_partial_sum_moment_scalar
#print axioms R36_poisson_harmonic_sum
end StrongMaximalEndpoint
