import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped FourierTransform Real Topology

theorem fourier_primitive_core (f G : ℝ → ℂ) (hc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (hG : Integrable G)
    (hG1 : Integrable (fun v : ℝ => v • G v))
    (heq : (fun v : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) • G v)
       =ᵐ[(volume : Measure ℝ)] fun v => (𝓕 f) (-v)) (x : ℝ) :
    (∫ y : ℝ in Iic x, f y) = (𝓕 G) x := by
  have hd (z : ℝ) : HasDerivAt (𝓕 G) (f z) z := by
    have H := Real.hasDerivAt_fourier hG hG1 z
    rw [Real.fourier_congr_ae heq z, ← Real.fourierInv_eq_fourier_comp_neg,
      hc.fourierInv_fourier_eq hf hF] at H
    exact H
  have ht : Tendsto (𝓕 G) atBot (𝓝 0) :=
    (Real.zero_at_infty_fourier G).mono_left atBot_le_cocompact
  simpa only [sub_zero] using (integral_Iic_of_hasDerivAt_of_tendsto'
    (fun z _ => hd z) hf.integrableOn ht)

#print axioms fourier_primitive_core
end StrongMaximalEndpoint
