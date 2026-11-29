import StrongMaximal.ChangedActionSpectralRates
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace StrongMaximalEndpoint
open scoped BigOperators

/-- Differentiation of the exact integer-time characteristic-power
difference.  No branch of a complex logarithm is needed. -/
theorem R41_tilt_power_telescope {j : ℕ} {P Q : ℝ → ℂ}
    (hP : ContDiffAt ℝ j P x) (hQ : ContDiffAt ℝ j Q x) (n : ℕ) :
    iteratedFDeriv ℝ j (fun η => P η ^ n - Q η ^ n) x =
      ∑ k ∈ Finset.range n,
        iteratedFDeriv ℝ j (fun η => (P η ^ k * Q η ^ (n-1-k)) * (P η-Q η)) x := by
  rw [show (fun η => P η ^ n - Q η ^ n) =
    (fun η => ∑ k ∈ Finset.range n, (P η^k*Q η^(n-1-k))*(P η-Q η)) by
      funext η
      rw [← Finset.sum_mul, geom_sum₂_mul]]
  exact iteratedFDeriv_fun_sum_apply
    (fun k _ => ((hP.pow k).mul (hQ.pow (n-1-k))).mul (hP.sub hQ))

/-- The zeroth-order majorant preserving all but one damping factor. -/
theorem R41_tilt_power_difference_le {P Q : ℂ} {q d : ℝ}
    (hq : 0 ≤ q) (hp : ‖P‖ ≤ q) (hr : ‖Q‖ ≤ q) (hd : ‖P-Q‖ ≤ d)
    (n : ℕ) :
    ‖P^n-Q^n‖ ≤ (n:ℝ)*q^(n-1)*d := by
  rw [← geom_sum₂_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range n, q^(n-1)*d := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h₁ := pow_le_pow_left₀ (norm_nonneg P) hp k
      have h₂ := pow_le_pow_left₀ (norm_nonneg Q) hr (n-1-k)
      have hus : k+(n-1-k)=n-1 := by have := Finset.mem_range.mp hk; omega
      calc
        _ ≤ (q^k*q^(n-1-k))*d :=
          mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hd
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [← pow_add, hus]
    _ = _ := by simp [mul_assoc]

/-- Odd Fourier amplitudes integrate to zero on the entire physical line. -/
theorem R41_integral_complex_odd_zero {f : ℝ → ℂ} (hf : Function.Odd f) :
    (∫ u, f u) = 0 := by
  have h := (MeasureTheory.Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding f
  change (∫ u : ℝ, f (-u)) = ∫ u, f u at h
  have he : (fun u => f (-u)) = (fun u => -f u) := funext hf
  rw [he, MeasureTheory.integral_neg] at h
  exact neg_eq_self.mp h

#print axioms R41_tilt_power_telescope
#print axioms R41_tilt_power_difference_le
#print axioms R41_integral_complex_odd_zero
end StrongMaximalEndpoint
