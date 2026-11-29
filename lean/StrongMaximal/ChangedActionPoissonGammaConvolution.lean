import StrongMaximal.ChangedActionPoissonPairDensity

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

theorem R36_gamma_int_conv (j k : ℕ) :
    gammaMeasure ((j:ℝ)+1) 1 ∗ gammaMeasure ((k:ℝ)+1) 1 =
      gammaMeasure (((j+k+1:ℕ):ℝ)+1) 1 := by
  have h_exp : gammaMeasure (1:ℝ) 1 = expMeasure 1 := rfl
  let _ (l : ℕ) : IsProbabilityMeasure (gammaMeasure ((l:ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, h_exp, Nat.add_zero] using gamma_int_conv_exp j
  | succ k ih =>
    rw [← gamma_int_conv_exp k, ← Measure.conv_assoc, ih, gamma_int_conv_exp]
    congr 2

#print axioms R36_gamma_int_conv
end StrongMaximalEndpoint
