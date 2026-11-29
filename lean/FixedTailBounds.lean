import FixedCDFCentralIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

noncomputable def actualWeightedChar {n : ℕ} (a : Fin n → ℝ) (c s u : ℝ) : ℝ :=
  ‖charFun (centeredScaledFixedLaw a c s) u‖/|u|

theorem actualWeightedChar_nonneg {n : ℕ} (a : Fin n → ℝ) (c s u : ℝ) :
    0 ≤ actualWeightedChar a c s u := by unfold actualWeightedChar; positivity

theorem measurable_actualWeightedChar {n : ℕ} (a : Fin n → ℝ) (c s : ℝ) :
    Measurable (actualWeightedChar a c s) :=
  measurable_charFun.norm.div measurable_id.abs

theorem actualWeightedChar_even {n : ℕ} (a : Fin n → ℝ) (c s u : ℝ) :
    actualWeightedChar a c s (-u) = actualWeightedChar a c s u := by
  simp [actualWeightedChar, charFun_neg]

theorem actual_weighted_mid_positive {n : ℕ} (a : Fin n → ℝ) (c : ℝ) {s L : ℝ}
    (hs : 0 < s) (hsn : s^2 ≤ 10*(n:ℝ)) (hL : 1 ≤ L) :
    IntegrableOn (actualWeightedChar a c s) (Ioc L s) ∧
    (∫ u in Ioc L s, actualWeightedChar a c s u) ≤
      Real.sqrt (80*Real.pi)*Real.exp (-L^2/80) := by
  let G : ℝ → ℝ := fun u => Real.exp (-L^2/80)*Real.exp (-(1/80:ℝ)*u^2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/80)).const_mul _
  have hpt : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc L s)), actualWeightedChar a c s u ≤ G u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hU
    rcases hU with ⟨huL,hus⟩
    have huone : 1 ≤ u := hL.trans huL.le
    have hu0 : 0 < u := zero_lt_one.trans_le huone
    have htu : |u/s| ≤ 1 := by
      rw [abs_div, abs_of_pos hu0, abs_of_pos hs, div_le_iff₀ hs, one_mul]
      exact hus
    have hcb := fixedIncrementSum_small_frequency a htu
    have hcoef : (1/40:ℝ) ≤ (n:ℝ)/(4*s^2) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<4*s^2)).2
      linarith
    have h1 : -(n:ℝ)*(u/s)^2/4 ≤ -u^2/40 := by
      rw [div_pow]
      have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
      calc
        _ = -((n:ℝ)/(4*s^2)*u^2) := by ring
        _ ≤ _ := by linarith
    have hLsq : L^2 ≤ u^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr huL.le) (show 0 ≤ u+L by linarith)]
    unfold actualWeightedChar
    rw [centeredScaledFixedLaw_charFun_norm, abs_of_pos hu0]
    calc
      _ ≤ ‖charFun (fixedIncrementSumLaw a) (u/s)‖ :=
        div_le_self (norm_nonneg _) huone
      _ ≤ Real.exp (-(n:ℝ)*(u/s)^2/4) := hcb
      _ ≤ Real.exp (-u^2/40) := Real.exp_le_exp.mpr h1
      _ ≤ G u := by
        unfold G
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
  have hf : IntegrableOn (actualWeightedChar a c s) (Ioc L s) := by
    refine hG.integrableOn.mono' (measurable_actualWeightedChar a c s).aestronglyMeasurable ?_
    filter_upwards [hpt] with u hu
    rwa [Real.norm_of_nonneg (actualWeightedChar_nonneg a c s u)]
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ u in Ioc L s,G u := integral_mono_ae hf hG.integrableOn hpt
    _ ≤ ∫ u,G u := setIntegral_le_integral hG (Eventually.of_forall fun u => by dsimp [G]; positivity)
    _ = _ := by
      unfold G
      rw [integral_const_mul, integral_gaussian]
      rw [show Real.pi/(1/80:ℝ)=80*Real.pi by ring, mul_comm]

#print axioms actual_weighted_mid_positive
#print axioms actualWeightedChar_even
end StrongMaximalEndpoint
