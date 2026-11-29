import FourierPrimitive

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped FourierTransform Real Topology

theorem norm_fourierDifferencePrimitive (f : ℝ → ℂ) (v : ℝ) :
    ‖fourierDifferencePrimitive f v‖ = ‖(𝓕 f) (-v)‖ / (2*Real.pi*|v|) := by
  unfold fourierDifferencePrimitive
  rw [norm_div]
  congr 1
  simp [norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- Quantitative Fourier inversion for the integrated error between densities;
frequency is in the Mathlib 2π convention. -/
theorem norm_integral_density_Iic_le_frequency (f : ℝ → ℂ)
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hG : Integrable (fourierDifferencePrimitive f)) (x : ℝ) :
    ‖∫ y : ℝ in Iic x, f y‖ ≤ ∫ v : ℝ, ‖(𝓕 f) (-v)‖ / (2*Real.pi*|v|) := by
  rw [integral_density_eq_fourier_primitive f hc hf hF hG]
  calc
    _ ≤ ∫ v, ‖fourierDifferencePrimitive f v‖ := Real.norm_fourier_le_integral_norm _ _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (norm_fourierDifferencePrimitive f))

#print axioms norm_integral_density_Iic_le_frequency
end StrongMaximalEndpoint
