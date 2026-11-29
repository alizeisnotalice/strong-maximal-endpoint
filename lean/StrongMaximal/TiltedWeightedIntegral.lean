import StrongMaximal.TiltedCentral
import Mathlib.MeasureTheory.Integral.Gamma

namespace StrongMaximalEndpoint
open MeasureTheory Set

noncomputable def weightedTiltedFourierError (a θ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  |u| * ‖charFun (standardizedTiltedSum a θ n) u -
    (Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖

def numericTiltedBand (n : ℕ) : Set ℝ :=
  {u | |u| / Real.sqrt n ≤ 1/12 ∧
    (43/6:ℝ)*(|u|^3/Real.sqrt n) ≤ 1 ∧ 1061*(|u|^4/(n:ℝ)) ≤ 1}

theorem measurableSet_numericTiltedBand (n : ℕ) : MeasurableSet (numericTiltedBand n) := by
  have h1 := measurableSet_le
    (by fun_prop : Measurable (fun u : ℝ => |u| / Real.sqrt n)) (measurable_const : Measurable (fun _ : ℝ => (1/12:ℝ)))
  have h2 := measurableSet_le
    (by fun_prop : Measurable (fun u : ℝ => (43/6:ℝ)*(|u|^3/Real.sqrt n))) (measurable_const : Measurable (fun _ : ℝ => (1:ℝ)))
  have h3 := measurableSet_le
    (by fun_prop : Measurable (fun u : ℝ => 1061*(|u|^4/(n:ℝ)))) (measurable_const : Measurable (fun _ : ℝ => (1:ℝ)))
  exact h1.inter (h2.inter h3)

theorem weightedTiltedFourierError_nonnegative (a θ : ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ weightedTiltedFourierError a θ n u := mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem standardizedTiltedSum_probability (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    IsProbabilityMeasure (standardizedTiltedSum a θ n) := by
  letI : ∀ i : Fin n, IsProbabilityMeasure (tiltedIncrement a θ) :=
    fun _ => tiltedIncrement_probability a θ hθ
  unfold standardizedTiltedSum centeredTiltedSum
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2
  infer_instance

theorem measurable_weightedTiltedFourierError (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    Measurable (weightedTiltedFourierError a θ n) := by
  letI := standardizedTiltedSum_probability a θ n hθ
  unfold weightedTiltedFourierError tiltedCubicPhase
  exact (by fun_prop : Measurable (fun u : ℝ => |u|)).mul
    ((measurable_charFun.sub (by fun_prop)).norm)

theorem integrable_abs_pow_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k*Real.exp (-x^2/2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num)
    (s:=(k:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  simp only [Real.rpow_natCast] at h
  refine h.mono (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |x|^k*Real.exp (-x^2/2)),
    Real.norm_eq_abs (x^k*Real.exp (-(1/2)*x^2)),
    abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rw [show -x^2/2 = -(1/2)*x^2 by ring]

theorem odd_abs_gaussian_moment (m : ℕ) :
    (∫ x : ℝ, |x|^(2*m+1)*Real.exp (-x^2/2)) = 2^(m+1)*(m.factorial:ℝ) := by
  let k := 2*m+1
  let f := fun x : ℝ => x^k*Real.exp (-x^2/2)
  have hf : (fun x : ℝ => |x|^k*Real.exp (-x^2/2)) = fun x => f |x| := by
    funext x
    simp [f, sq_abs]
  change (∫ x : ℝ, |x|^k*Real.exp (-x^2/2)) = _
  rw [hf, integral_comp_abs]
  have hg := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)) (b:=1/2)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num] at hg
  simp only [Real.rpow_natCast] at hg
  have hg' : (∫ x : ℝ in Ioi 0, f x) =
      (1/2:ℝ)^(-((k:ℝ)+1)/2)*(1/2)*Real.Gamma (((k:ℝ)+1)/2) := by
    convert hg using 2 <;> unfold f <;> ring
  rw [hg', show ((k:ℝ)+1)/2=(m:ℝ)+1 by dsimp [k]; push_cast; ring,
    show -((k:ℝ)+1)/2= -((m+1:ℕ):ℝ) by dsimp [k]; push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  rw [div_pow, one_pow, one_div, inv_inv]
  ring

/-- Integration of the actual first-derivative Fourier error on the
entire numerical central region, with a numerical O(1/n) constant. -/
theorem centered_weighted_error_integral (a θ : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    (∫ u in numericTiltedBand n, weightedTiltedFourierError a θ n u) ≤ 40000/(n:ℝ) := by
  let G := fun (u : ℝ) =>
    ((2122:ℝ)/(n:ℝ))*(|u|^5*Real.exp (-u^2/2))+
      ((1849/36:ℝ)/(n:ℝ))*(|u|^7*Real.exp (-u^2/2))
  have hG : Integrable G := ((integrable_abs_pow_gaussian 5).const_mul _).add
    ((integrable_abs_pow_gaussian 7).const_mul _)
  have hG0 (u : ℝ) : 0 ≤ G u := by dsimp [G]; positivity
  have hpoint : ∀ᵐ u ∂((volume:Measure ℝ).restrict (numericTiltedBand n)),
      weightedTiltedFourierError a θ n u ≤ G u := by
    filter_upwards [ae_restrict_mem (measurableSet_numericTiltedBand n)] with u hu
    obtain ⟨h1,h2,h3⟩ := hu
    apply (standardizedTiltedSum_first_weight_numeric a θ u hn ha hθ0 hθ h1 h2 h3).trans_eq
    dsimp [G]
    ring
  have hF : IntegrableOn (weightedTiltedFourierError a θ n) (numericTiltedBand n) := by
    refine hG.integrableOn.mono' (measurable_weightedTiltedFourierError a θ n (by linarith)).aestronglyMeasurable ?_
    filter_upwards [hpoint] with u hu
    rwa [Real.norm_of_nonneg (weightedTiltedFourierError_nonnegative a θ n u)]
  have h5 : (∫ u : ℝ, |u|^5*Real.exp (-u^2/2)) = 16 := by
    convert odd_abs_gaussian_moment 2 using 1 <;> norm_num
  have h7 : (∫ u : ℝ, |u|^7*Real.exp (-u^2/2)) = 96 := by
    convert odd_abs_gaussian_moment 3 using 1 <;> norm_num
  calc
    _ ≤ ∫ u in numericTiltedBand n, G u := integral_mono_ae hF hG.integrableOn hpoint
    _ ≤ ∫ u, G u := setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)
    _ ≤ _ := by
      dsimp [G]
      rw [integral_add ((integrable_abs_pow_gaussian 5).const_mul _)
        ((integrable_abs_pow_gaussian 7).const_mul _), integral_const_mul, integral_const_mul, h5,h7]
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      field_simp [hn'.ne']
      norm_num

#print axioms odd_abs_gaussian_moment
#print axioms centered_weighted_error_integral

noncomputable def numericTiltedCutoff (n : ℕ) : ℝ := (n:ℝ)^(1/6:ℝ)/16

theorem tilted_growing_band_subset (n : ℕ) (hn : 0 < n) :
    {u : ℝ | |u| ≤ numericTiltedCutoff n} ⊆ numericTiltedBand n := by
  intro u hu
  let q := (n:ℝ)^(1/6:ℝ)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hq : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
  have hq0 : 0 ≤ q := by linarith
  have hq6 : q^6 = (n:ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hq3 : q^3 = Real.sqrt n := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hn0.le (pow_nonneg hq0 _)).2
    rw [← pow_mul, show (3:ℕ)*2=6 by decide, hq6]
  have h14 : q ≤ q^3 := by
    have h := one_le_pow₀ hq (n:=2)
    nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr h)]
  have h46 : q^4 ≤ q^6 := by
    have hh := one_le_pow₀ hq (n:=2)
    nlinarith only [mul_nonneg (pow_nonneg hq0 4) (sub_nonneg.mpr hh)]
  change |u| ≤ q/16 at hu
  have h1 := (mul_le_mul_of_nonneg_right h14 (by norm_num : (0:ℝ) ≤ 1/16))
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hu 4
  have hsr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  change |u| / Real.sqrt n ≤ 1/12 ∧
    (43/6:ℝ)*(|u|^3/Real.sqrt n) ≤ 1 ∧ 1061*(|u|^4/(n:ℝ)) ≤ 1
  refine ⟨(div_le_iff₀ hsr).2 ?_,?_,?_⟩
  · rw [← hq3]
    linarith only [hu,h1,pow_nonneg hq0 3]
  · rw [← mul_div_assoc, div_le_iff₀ hsr, one_mul, ← hq3]
    rw [div_pow] at h3
    linarith only [h3,pow_nonneg hq0 3]
  · rw [← mul_div_assoc, div_le_iff₀ hn0, one_mul, ← hq6]
    rw [div_pow] at h4
    linarith only [h4,h46,pow_nonneg hq0 4]

theorem growing_band_weighted_error_integral (a θ : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    (∫ u in {u : ℝ | |u| ≤ numericTiltedCutoff n}, weightedTiltedFourierError a θ n u) ≤
      40000/(n:ℝ) := by
  let G := fun (u : ℝ) =>
    ((2122:ℝ)/(n:ℝ))*(|u|^5*Real.exp (-u^2/2))+
      ((1849/36:ℝ)/(n:ℝ))*(|u|^7*Real.exp (-u^2/2))
  have hG : Integrable G := ((integrable_abs_pow_gaussian 5).const_mul _).add
    ((integrable_abs_pow_gaussian 7).const_mul _)
  have hpoint : ∀ᵐ u ∂((volume:Measure ℝ).restrict (numericTiltedBand n)),
      weightedTiltedFourierError a θ n u ≤ G u := by
    filter_upwards [ae_restrict_mem (measurableSet_numericTiltedBand n)] with u hu
    obtain ⟨h1,h2,h3⟩ := hu
    apply (standardizedTiltedSum_first_weight_numeric a θ u hn ha hθ0 hθ h1 h2 h3).trans_eq
    dsimp [G]
    ring
  have hF : IntegrableOn (weightedTiltedFourierError a θ n) (numericTiltedBand n) := by
    refine hG.integrableOn.mono' (measurable_weightedTiltedFourierError a θ n (by linarith)).aestronglyMeasurable ?_
    filter_upwards [hpoint] with u hu
    rwa [Real.norm_of_nonneg (weightedTiltedFourierError_nonnegative a θ n u)]
  have hset : MeasurableSet {u : ℝ | |u| ≤ numericTiltedCutoff n} :=
    measurableSet_le (by fun_prop : Measurable (fun u : ℝ => |u|)) measurable_const
  exact (setIntegral_mono_set hF
    (Filter.Eventually.of_forall (weightedTiltedFourierError_nonnegative a θ n))
    (Filter.Eventually.of_forall (tilted_growing_band_subset n hn))).trans
      (centered_weighted_error_integral a θ hn ha hθ0 hθ)

#print axioms tilted_growing_band_subset
#print axioms growing_band_weighted_error_integral
end StrongMaximalEndpoint
