import StrongMaximal.IncrementDensityBound
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem exp_one_charFun (t : ℝ) :
    charFun (expMeasure 1) t = 1 / (1 - (t : ℂ) * Complex.I) := by
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
    ∂(volume.withDensity (gammaPDF 1 1))) = _
  have hfin : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), gammaPDF 1 1 x < ⊤ :=
    Filter.Eventually.of_forall fun x => by
      rw [exp_one_density]
      split_ifs <;> simp
  rw [integral_withDensity_eq_integral_toReal_smul measurable_exp_one_density hfin]
  have hfun : (fun x : ℝ => (gammaPDF 1 1 x).toReal •
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      (Ici (0 : ℝ)).indicator (fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I - 1) * x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exp_one_density, if_pos hx, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        indicator_of_mem hx, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [exp_one_density, if_neg hx, ENNReal.toReal_zero, zero_smul, indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have ha : ((t : ℂ) * Complex.I - 1).re < 0 := by simp [Complex.mul_re]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, neg_eq_iff_eq_neg, ← div_neg]
  congr 1
  ring

#print axioms exp_one_charFun
end StrongMaximalEndpoint
