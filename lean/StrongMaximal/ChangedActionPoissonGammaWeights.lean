import StrongMaximal.ChangedActionPredecessorPayoff

open MeasureTheory
open scoped BigOperators
namespace StrongMaximalEndpoint

/-- The Gamma part of R36 (5), pointwise, including the negative half-line. -/
theorem R36_gamma_raise_two {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (x^2/((k:ℝ)+2))*positiveGammaDensity k x =
      ((k:ℝ)+1)*positiveGammaDensity (k+2) x := by
  unfold positiveGammaDensity
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [pow_add]
    field_simp
    <;> ring
  · simp [max_eq_right (le_of_not_ge hx), zero_pow hk.ne',
      zero_pow (show k+2 ≠ 0 by omega)]

theorem R36_choose_pair (n k : ℕ) :
    (n+2).choose (k+1)*(k+1)*(n+1-k) = (n+2)*(n+1)*n.choose k := by
  calc
    _ = ((n+2).choose k*(n+2-k))*(n+1-k) := by rw [Nat.choose_succ_right_eq]
    _ = ((n+1).choose k*(n+2))*(n+1-k) := by
      rw [← Nat.choose_mul_succ_eq (n+1) k]
    _ = (n+2)*((n+1).choose k*(n+1-k)) := by ac_rfl
    _ = _ := by rw [← Nat.choose_mul_succ_eq n k]; ac_rfl

noncomputable def R36_binWeight (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ)*p^k*(1-p)^(n-k)

noncomputable def R36_mixedDensity (j n : ℕ) (a p r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), R36_binWeight n p k*positiveGammaDensity j (r-a*k)

theorem R36_binWeight_pair {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    ((k+1:ℕ):ℝ)*((n+1-k:ℕ):ℝ)*R36_binWeight (n+2) p (k+1) =
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*p*(1-p)*R36_binWeight n p k := by
  have hc : ((n+2).choose (k+1):ℝ)*((k+1:ℕ):ℝ)*((n+1-k:ℕ):ℝ) =
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*(n.choose k:ℝ) := by
    exact_mod_cast R36_choose_pair n k
  unfold R36_binWeight
  rw [show n+2-(k+1)=n-k+1 by omega, pow_succ, pow_succ]
  calc
    _ = (((n+2).choose (k+1):ℝ)*((k+1:ℕ):ℝ)*((n+1-k:ℕ):ℝ)) *
      (p^k*p*(1-p)^(n-k)*(1-p)) := by ring
    _ = _ := by rw [hc]; ring

/-- The integer-factor-weighted binomial density equals its shifted
two-step-smaller binomial companion, without an asymptotic approximation. -/
theorem R36_binomial_density_reduce_two (j n : ℕ) (a p r : ℝ) :
    ∑ k ∈ Finset.range (n+3), (k:ℝ)*((n+2-k:ℕ):ℝ)*
      (R36_binWeight (n+2) p k*positiveGammaDensity j (r-a*k)) =
    ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*p*(1-p)*R36_mixedDensity j n a p (r-a) := by
  let F := fun k : ℕ => (k:ℝ)*((n+2-k:ℕ):ℝ)*
      (R36_binWeight (n+2) p k*positiveGammaDensity j (r-a*k))
  let A := ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*p*(1-p)
  change ∑ k ∈ Finset.range (n+3), F k = A*_
  rw [show n+3=(n+2)+1 by omega, Finset.sum_range_succ]
  have hlast : F (n+2) = 0 := by unfold F; simp
  rw [hlast, add_zero, show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
  have hfirst : F 0 = 0 := by unfold F; simp
  rw [hfirst, add_zero]
  unfold R36_mixedDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  change F (k+1) = _
  unfold F
  rw [show n+2-(k+1)=n+1-k by omega]
  rw [← mul_assoc, R36_binWeight_pair hkn]
  rw [show r-a*((k+1:ℕ):ℝ)=r-a-a*(k:ℝ) by push_cast; ring]
  unfold A
  ring

/-- R36 (5) as an exact identity of the explicit finite Gamma/Binomial mixtures.
Left is the density-weighted posterior expression, without division by f. -/
theorem R36_auxiliary_density_finite_exact (n : ℕ) (a p r : ℝ) :
    ∑ k ∈ Finset.range (n+3),
      (((r-a*k)^2/((n:ℝ)+3)+a^2*(k:ℝ)*((n+2-k:ℕ):ℝ)/((n:ℝ)+1)) *
        (R36_binWeight (n+2) p k*positiveGammaDensity (n+1) (r-a*k))) =
    ((n:ℝ)+2)*R36_mixedDensity (n+3) (n+2) a p r +
      a^2*((n:ℝ)+2)*p*(1-p)*R36_mixedDensity (n+1) n a p (r-a) := by
  let W := fun k : ℕ => R36_binWeight (n+2) p k*positiveGammaDensity (n+1) (r-a*k)
  let v := fun k : ℕ => (r-a*k)^2/((n:ℝ)+3)
  let b := fun k : ℕ => (k:ℝ)*((n+2-k:ℕ):ℝ)
  let F := Finset.range (n+3)
  change ∑ k ∈ F, (v k+a^2*(k:ℝ)*((n+2-k:ℕ):ℝ)/((n:ℝ)+1))*W k = _
  have hsplit : ∑ k ∈ F, (v k+a^2*(k:ℝ)*((n+2-k:ℕ):ℝ)/((n:ℝ)+1))*W k =
      (∑ k ∈ F, v k*W k) + a^2/((n:ℝ)+1)*(∑ k ∈ F, b k*W k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by unfold b; ring)
  rw [hsplit]
  have hg : (∑ k ∈ F, v k*W k) = ((n:ℝ)+2)*R36_mixedDensity (n+3) (n+2) a p r := by
    unfold R36_mixedDensity
    rw [Finset.mul_sum]
    apply Finset.sum_congr (by rfl)
    intro k _
    unfold v W
    have h := R36_gamma_raise_two (k:=n+1) (by omega) (r-a*k)
    push_cast at h
    calc
      _ = R36_binWeight (n+2) p k*((r-a*k)^2/((n:ℝ)+3)*positiveGammaDensity (n+1) (r-a*k)) := by ring
      _ = _ := by rw [show (n:ℝ)+3=(n:ℝ)+1+2 by ring, h]; ring
  rw [hg]
  have hB : ∑ k ∈ F, b k*W k =
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*p*(1-p)*R36_mixedDensity (n+1) n a p (r-a) :=
    R36_binomial_density_reduce_two (n+1) n a p r
  rw [hB]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]
  <;> ring

#print axioms R36_auxiliary_density_finite_exact
#print axioms R36_gamma_raise_two
#print axioms R36_choose_pair
#print axioms R36_binomial_density_reduce_two
end StrongMaximalEndpoint
