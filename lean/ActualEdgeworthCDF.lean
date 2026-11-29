import EdgeworthReference

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set Filter
open scoped FourierTransform ENNReal

noncomputable def edgeCharacteristic (k u : ℝ) : ℂ :=
  Complex.ofReal (Real.exp (-(u^2/2))) *
    (1+Complex.ofReal k*((u:ℂ)*Complex.I)^3/6)

noncomputable def edgeFrequencyError {n : ℕ} (a : Fin n → ℝ) (c s k v : ℝ) : ℂ :=
  charFun (centeredScaledFixedLaw a c s) (-2*Real.pi*v) -
    edgeCharacteristic k (-2*Real.pi*v)

theorem edgeRef_integrable (k : ℝ) : Integrable (edgeRef k) := by
  have hG : Integrable edgeG := integrable_gaussianPDFReal _ _
  exact hG.sub (edgeG3_integrable.const_mul (k/6))

theorem edgeRef_continuous (k : ℝ) : Continuous (edgeRef k) := by
  have hG : Continuous edgeG := continuous_iff_continuousAt.mpr fun x => (edgeG_hasDerivAt x).continuousAt
  have h3 : Continuous edgeG3 := by unfold edgeG3; exact (by fun_prop : Continuous (fun x : ℝ => 3*x-x^3)).mul hG
  exact hG.sub (continuous_const.mul h3)

/-- Explicit probability and signed reference are connected in the
frequency-to-CDF bound. The two hypotheses are absolute frequency integrability. -/
theorem actualEdgeworthCDF_frequency_bound {n : ℕ} (hn : 0 < n)
    (a : Fin (n+1) → ℝ) (c k : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ)
    (hF : Integrable (edgeFrequencyError a c s k))
    (hD : Integrable (fun v : ℝ => edgeFrequencyError a c s k (-v) /
      (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)))) :
    |(centeredScaledFixedLaw a c s (Iic z)).toReal -
     ((∫ x in Iic z, edgeG x) - k/6*edgeG2 z)| ≤
       ∫ v : ℝ, ‖edgeFrequencyError a c s k (-v)‖/(2*Real.pi*|v|) := by
  let g := actualStandardizedDensity a c s
  let h := fun x => g x-edgeRef k x
  let f : ℝ → ℂ := fun x => (h x : ℂ)
  have hgi : Integrable g := actualStandardizedDensity_integrable hn a c hs
  have hri : Integrable (edgeRef k) := edgeRef_integrable k
  have hfi : Integrable f := (hgi.sub hri).ofReal
  have hfc : Continuous f := Complex.continuous_ofReal.comp
    ((actualStandardizedDensity_continuous hn a c s).sub (edgeRef_continuous k))
  have hspec : (𝓕 f) = edgeFrequencyError a c s k := by
    funext v
    change 𝓕 (fun x : ℝ => ((g x-edgeRef k x : ℝ):ℂ)) v = _
    simp only [Complex.ofReal_sub]
    calc
      _ = (𝓕 (fun x : ℝ => (g x : ℂ))) v -
        (𝓕 (fun x : ℝ => (edgeRef k x : ℂ))) v := realFourier_sub hgi.ofReal hri.ofReal v
      _ = _ := by
        unfold edgeFrequencyError edgeCharacteristic
        exact congrArg₂ (fun x y : ℂ => x-y)
          (actualStandardizedDensity_fourier hn a c hs v) (edgeRef_fourier k v)
  have hh : Integrable (fourierDifferencePrimitive f) := by
    unfold fourierDifferencePrimitive
    rw [hspec]
    exact hD
  have hb := norm_integral_density_Iic_le_frequency f hfc hfi (by rwa [hspec]) hh z
  rw [hspec] at hb
  rw [actualStandardizedDensity_cdf hn a c hs z, ← edgeRef_integral_Iic k z]
  change |(∫ x in Iic z, g x) - (∫ x in Iic z, edgeRef k x)| ≤ _
  rw [← integral_sub hgi.integrableOn hri.integrableOn]
  change |∫ x in Iic z, h x| ≤ _
  change ‖∫ x in Iic z, (h x:ℂ)‖ ≤ _ at hb
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

#print axioms actualEdgeworthCDF_frequency_bound
end StrongMaximalEndpoint
