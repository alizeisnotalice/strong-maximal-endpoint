import FixedCentralNumeric
import StrongMaximal.TiltedWeightedIntegral

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

def fixedCDFNumericBand (n : ℕ) : Set ℝ :=
  {u : ℝ | |u|/Real.sqrt n ≤ 1/12 ∧ (29/6)*|u|^3/Real.sqrt n ≤ 1 ∧
    1054*|u|^4/(n:ℝ) ≤ 1}

theorem measurableSet_fixedCDFNumericBand (n : ℕ) : MeasurableSet (fixedCDFNumericBand n) := by
  unfold fixedCDFNumericBand
  change MeasurableSet ({u : ℝ | |u|/Real.sqrt n ≤ 1/12} ∩
    ({u : ℝ | (29/6)*|u|^3/Real.sqrt n ≤ 1} ∩ {u : ℝ | 1054*|u|^4/(n:ℝ) ≤ 1}))
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))

noncomputable def fixedCDFWeightedError {n : ℕ} (a : Fin n → ℝ) (u : ℝ) : ℝ :=
  let M := ∑ i, fourierMean (a i)
  let V := ∑ i, fourierVar (a i)
  let K := ∑ i, fourierK3 (a i)
  let s := Real.sqrt V
  ‖charFun (centeredScaledFixedLaw a M s) u - edgeCharacteristic (K/s^3) u‖ / |u|

theorem fixedCDFWeightedError_nonneg {n : ℕ} (a : Fin n → ℝ) (u : ℝ) :
    0 ≤ fixedCDFWeightedError a u := by unfold fixedCDFWeightedError; positivity

theorem measurable_fixedCDFWeightedError {n : ℕ} (a : Fin n → ℝ) :
    Measurable (fixedCDFWeightedError a) := by
  unfold fixedCDFWeightedError edgeCharacteristic
  dsimp only
  have hz : Measurable (fun u : ℝ =>
    Complex.ofReal (Real.exp (-(u^2/2))) *
      (1 + Complex.ofReal ((∑ i, fourierK3 (a i))/Real.sqrt (∑ i, fourierVar (a i))^3)*
        ((u:ℂ)*Complex.I)^3/6)) := by fun_prop
  exact (measurable_charFun.sub hz).norm.div measurable_id.abs

theorem fixedCDF_numeric_integral {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 3) :
    IntegrableOn (fixedCDFWeightedError a) (fixedCDFNumericBand n) ∧
      (∫ u in fixedCDFNumericBand n, fixedCDFWeightedError a u) ≤ 9000/(n:ℝ) := by
  let G := fun u : ℝ => (2108/(n:ℝ))*(|u|^3*Real.exp (-u^2/2)) +
    ((841/36)/(n:ℝ))*(|u|^5*Real.exp (-u^2/2))
  have hG : Integrable G := ((integrable_abs_pow_gaussian 3).const_mul _).add
    ((integrable_abs_pow_gaussian 5).const_mul _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hpoint : ∀ᵐ u ∂((volume:Measure ℝ).restrict (fixedCDFNumericBand n)),
      fixedCDFWeightedError a u ≤ G u := by
    filter_upwards [ae_restrict_mem (measurableSet_fixedCDFNumericBand n)] with u hu
    obtain ⟨h1,h2,h3⟩ := hu
    by_cases hu0 : u = 0
    · subst u
      simp [G, fixedCDFWeightedError]
    · unfold fixedCDFWeightedError
      dsimp only
      have h := fixedCentral_numeric hn a ha u h1 h2 h3
      refine (div_le_div_of_nonneg_right h (abs_nonneg u)).trans_eq ?_
      dsimp [G]
      have hpos : |u| ≠ 0 := abs_ne_zero.mpr hu0
      rw [show -(u^2/2) = -u^2/2 by ring]
      field_simp [hpos, hn'.ne']
      <;> ring
  have hF : IntegrableOn (fixedCDFWeightedError a) (fixedCDFNumericBand n) := by
    refine hG.integrableOn.mono' (measurable_fixedCDFWeightedError a).aestronglyMeasurable ?_
    filter_upwards [hpoint] with u hu
    rwa [Real.norm_of_nonneg (fixedCDFWeightedError_nonneg a u)]
  refine ⟨hF, ?_⟩
  have h3 : (∫ u : ℝ, |u|^3*Real.exp (-u^2/2)) = 4 := by
    convert odd_abs_gaussian_moment 1 using 1 <;> norm_num
  have h5 : (∫ u : ℝ, |u|^5*Real.exp (-u^2/2)) = 16 := by
    convert odd_abs_gaussian_moment 2 using 1 <;> norm_num
  calc
    _ ≤ ∫ u in fixedCDFNumericBand n, G u := integral_mono_ae hF hG.integrableOn hpoint
    _ ≤ ∫ u, G u := setIntegral_le_integral hG (Eventually.of_forall fun x => by dsimp [G]; positivity)
    _ ≤ _ := by
      dsimp [G]
      rw [integral_add ((integrable_abs_pow_gaussian 3).const_mul _)
        ((integrable_abs_pow_gaussian 5).const_mul _), integral_const_mul, integral_const_mul, h3,h5]
      field_simp [hn'.ne']
      norm_num

theorem fixedCDF_growing_band_integral {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 3) :
    let S := {u : ℝ | |u| ≤ numericTiltedCutoff n}
    IntegrableOn (fixedCDFWeightedError a) S ∧
      (∫ u in S, fixedCDFWeightedError a u) ≤ 9000/(n:ℝ) := by
  let S := {u : ℝ | |u| ≤ numericTiltedCutoff n}
  have hsub : S ⊆ fixedCDFNumericBand n := by
    intro u hu
    obtain ⟨h1,h3,h4⟩ := tilted_growing_band_subset n hn hu
    have h3non : 0 ≤ |u|^3/Real.sqrt n := by positivity
    have h4non : 0 ≤ |u|^4/(n:ℝ) := by positivity
    refine ⟨h1, ?_, ?_⟩
    · rw [mul_div_assoc]
      linarith
    · rw [mul_div_assoc]
      linarith
  have ⟨hi,hb⟩ := fixedCDF_numeric_integral hn a ha
  refine ⟨hi.mono_set hsub, ?_⟩
  exact (setIntegral_mono_set hi (Eventually.of_forall (fixedCDFWeightedError_nonneg a))
    (Eventually.of_forall hsub)).trans hb

#print axioms fixedCDF_growing_band_integral
#print axioms fixedCDF_numeric_integral
end StrongMaximalEndpoint
