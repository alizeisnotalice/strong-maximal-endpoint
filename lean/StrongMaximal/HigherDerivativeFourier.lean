import StrongMaximal.TiltedDerivativeInversion

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped FourierTransform ENat

/-- Generic finite-order, real-valued Fourier inversion bounds. The order
zero assumption is included in the weighted L1 family. -/
theorem real_iterated_bound_of_fourier_weights {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Integrable f) (j : ℕ)
    (hw : ∀ k : ℕ, k ≤ j →
      Integrable (fun u : ℝ => |u|^k * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖)) :
    ContDiff ℝ j f ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤
      (2*Real.pi)^j*(∫ u : ℝ, |u|^j * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖) := by
  let g := fun x : ℝ => (f x:ℂ)
  let F := 𝓕 g
  have hg : Integrable g := hf.ofReal
  have hgc : Continuous g := Complex.continuous_ofReal.comp hc
  have hFc : Continuous F := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hF : Integrable F := by
    refine (hw 0 (Nat.zero_le j)).mono' hFc.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun u => by
      change ‖F u‖ ≤ |u|^0*‖F u‖
      simp)
  have hinv : (fun v : ℝ => (𝓕 F) (-v)) = g := by
    funext v
    rw [← Real.fourierInv_eq_fourier_neg]
    exact congrFun (hgc.fourierInv_fourier_eq hg hF) v
  have hEn (k : ℕ) (hk : (k:ℕ∞) ≤ j) : k ≤ j := by exact_mod_cast hk
  have hnorm (k : ℕ) (hk : (k:ℕ∞) ≤ j) :
      Integrable (fun u : ℝ => ‖u‖^k * ‖F u‖) := by
    simpa only [Real.norm_eq_abs] using hw k (hEn k hk)
  have hs (k : ℕ) (hk : (k:ℕ∞) ≤ j) :
      Integrable (fun u : ℝ => (u^k:ℝ) • F u) := by
    refine (hnorm k hk).mono' ((continuous_id.pow k).smul hFc).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun u => by rw [norm_smul,norm_pow])
  have hcFour : ContDiff ℝ j (𝓕 F) := Real.contDiff_fourier hnorm
  have hCg : ContDiff ℝ j g := by
    rw [← hinv]
    exact hcFour.comp contDiff_id.neg
  have hRe : f = Complex.reCLM ∘ g := rfl
  refine ⟨by rw [hRe]; exact Complex.reCLM.contDiff.comp hCg,?_⟩
  intro x
  have hD : iteratedDeriv j f x = (iteratedDeriv j g x).re := by
    conv_lhs => rw [hRe]
    simp only [iteratedDeriv]
    rw [Complex.reCLM.iteratedFDeriv_comp_left hCg.contDiffAt le_rfl]
    rfl
  rw [hD]
  refine (Complex.abs_re_le_norm _).trans ?_
  let W := fun u : ℝ => (-2*Real.pi*Complex.I*u)^j • F u
  have hDeriv : iteratedDeriv j g x = (-1:ℝ)^j • (𝓕 W) (-x) := by
    rw [← hinv, iteratedDeriv_comp_neg, Real.iteratedDeriv_fourier hs le_rfl]
  rw [hDeriv, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ∫ u : ℝ, ‖W u‖ := Real.norm_fourier_le_integral_norm W (-x)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        change ‖(-2*Real.pi*Complex.I*u)^j • F u‖ = (2*Real.pi)^j*(|u|^j*‖F u‖)
        have ha : ‖(-2:ℂ)*Real.pi‖ = 2*Real.pi := by
          rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
          norm_num
        rw [norm_smul, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, ha,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_assoc]

#print axioms real_iterated_bound_of_fourier_weights
end StrongMaximalEndpoint
