import StrongMaximal.TiltedWeightedIntegral

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped Topology

noncomputable def weightedTiltedSpectrum (a θ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  |u| * ‖charFun (standardizedTiltedSum a θ n) u‖

theorem standardizedTiltedSum_charFun_nat (a θ : ℝ) (n : ℕ) (u : ℝ) :
    charFun (standardizedTiltedSum a θ n) u =
      charFun (centeredTiltedSum a θ n) (u/tiltedStandardDeviation a θ n) := by
  unfold standardizedTiltedSum
  rw [charFun_map_mul]
  congr 1
  ring

theorem measurable_weightedTiltedSpectrum (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    Measurable (weightedTiltedSpectrum a θ n) := by
  letI := standardizedTiltedSum_probability a θ n hθ
  unfold weightedTiltedSpectrum
  exact (by fun_prop : Measurable (fun u : ℝ => |u|)).mul measurable_charFun.norm

theorem tiltedStandardDeviation_pos (a θ : ℝ) {n : ℕ} (hn : 0 < n) (hθ : θ < 1) :
    0 < tiltedStandardDeviation a θ n :=
  Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hn) (tiltedVariance_pos a θ hθ))

/-- Three powers supply integrability of the first derivative on the
outer band; every additional power supplies the strict geometric factor. -/
theorem tilted_weighted_outer_pointwise (a θ u : ℝ) (m : ℕ)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hu : tiltedStandardDeviation a θ (m+3) < |u|) :
    weightedTiltedSpectrum a θ (m+3) u ≤
      (1/Real.sqrt 2)^m*(tiltedStandardDeviation a θ (m+3))^3*|u|^(-2:ℝ) := by
  let s := tiltedStandardDeviation a θ (m+3)
  let t := u/s
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ
  have hu0 : 0 < |u| := hs.trans hu
  have hT : 1 < |t| := by
    change 1 < |u/s|
    rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, one_mul]
    exact hu
  have ha : |t| ≤ Real.sqrt (1+t^2) := by
    have he := Real.sqrt_le_sqrt (show t^2 ≤ 1+t^2 by linarith)
    rwa [Real.sqrt_sq_eq_abs] at he
  have hb : Real.sqrt 2 ≤ Real.sqrt (1+t^2) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hT.le 2
    rw [one_pow,sq_abs] at he
    exact Real.sqrt_le_sqrt (by linarith only [he])
  have ha' := one_div_le_one_div_of_le (zero_lt_one.trans hT) ha
  have hb' := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)) hb
  have hpost := centeredTiltedSum_charFun_norm_le a θ t hθ0 hθ (m+3)
  rw [pow_add] at hpost
  have he : ‖charFun (centeredTiltedSum a θ (m+3)) t‖ ≤
      (1/Real.sqrt 2)^m*(1 / |t|)^3 :=
    hpost.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hb' m)
      (pow_le_pow_left₀ (by positivity) ha' 3) (by positivity) (by positivity))
  unfold weightedTiltedSpectrum
  rw [standardizedTiltedSum_charFun_nat]
  change |u| * ‖charFun (centeredTiltedSum a θ (m+3)) t‖ ≤ _
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq ?_
  unfold t
  rw [abs_div, abs_of_pos hs, show (-2:ℝ)=((-2:ℤ):ℝ) by norm_num,
    Real.rpow_intCast, zpow_neg]
  change |u| * ((1/Real.sqrt 2)^m*(1/(|u|/s))^3) = (1/Real.sqrt 2)^m*s^3*(|u|^2)⁻¹
  field_simp [hu0.ne',hs.ne']

/-- Explicit positive outer-tail derivative integral for the actual tilted
standardized sum. The negative half has the identical pointwise bound. -/
theorem tilted_weighted_outer_positive_integral (a θ : ℝ) (m : ℕ)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    (∫ u in Ioi (tiltedStandardDeviation a θ (m+3)),
      weightedTiltedSpectrum a θ (m+3) u) ≤
      (1/Real.sqrt 2)^m * (tiltedStandardDeviation a θ (m+3))^2 := by
  let s := tiltedStandardDeviation a θ (m+3)
  let C := (1/Real.sqrt 2)^m*s^3
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ
  have hG : IntegrableOn (fun u : ℝ => C*u^(-2:ℝ)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hs).const_mul C
  have hm : ∀ᵐ u ∂((volume:Measure ℝ).restrict (Ioi s)),
      weightedTiltedSpectrum a θ (m+3) u ≤ C*u^(-2:ℝ) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=s))] with u hu
    have hu0 : 0 < u := hs.trans hu
    have h := tilted_weighted_outer_pointwise a θ u m hθ0 hθ
      (by rwa [abs_of_pos hu0])
    rwa [abs_of_pos hu0] at h
  have hF : IntegrableOn (weightedTiltedSpectrum a θ (m+3)) (Ioi s) := by
    refine hG.mono' (measurable_weightedTiltedSpectrum a θ (m+3) hθ).aestronglyMeasurable ?_
    filter_upwards [hm] with u hu
    unfold weightedTiltedSpectrum at hu ⊢
    rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  change (∫ u in Ioi s, weightedTiltedSpectrum a θ (m+3) u) ≤ _
  calc
    _ ≤ ∫ u in Ioi s, C*u^(-2:ℝ) := integral_mono_ae hF hG hm
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hs]
      have h : (-2:ℝ)+1 = -1 := by norm_num
      rw [h, Real.rpow_neg_one]
      unfold C
      change (1/Real.sqrt 2)^m*s^3*(-s⁻¹/(-1)) = (1/Real.sqrt 2)^m*s^2
      field_simp [hs.ne']

#print axioms tilted_weighted_outer_pointwise
#print axioms tilted_weighted_outer_positive_integral

theorem weightedTiltedSpectrum_even (a θ : ℝ) (n : ℕ) (u : ℝ) :
    weightedTiltedSpectrum a θ n (-u) = weightedTiltedSpectrum a θ n u := by
  simp [weightedTiltedSpectrum, charFun_neg]

theorem tilted_weighted_outer_negative_integral (a θ : ℝ) (m : ℕ)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    (∫ u in Iio (-tiltedStandardDeviation a θ (m+3)),
      weightedTiltedSpectrum a θ (m+3) u) ≤
      (1/Real.sqrt 2)^m * (tiltedStandardDeviation a θ (m+3))^2 := by
  rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,
    show (fun u => weightedTiltedSpectrum a θ (m+3) (-u)) =
      weightedTiltedSpectrum a θ (m+3) from funext (weightedTiltedSpectrum_even a θ (m+3))]
  exact tilted_weighted_outer_positive_integral a θ m hθ0 hθ

theorem tiltedVariance_le_thirteen (a θ : ℝ) (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    tiltedVariance a θ ≤ 13 := by
  have h1 : 0 < 1-θ := by linarith
  have h2 : (1-θ)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ h1).2
    linarith
  have hi := pow_le_pow_left₀ (inv_pos.mpr h1).le h2 2
  have ha2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at ha2
  have hp := tiltedActionP_nonneg a θ
  have hp1 := tiltedActionP_le_one a θ
  have hq : 0 ≤ 1-tiltedActionP a θ := by linarith
  have hq1 : 1-tiltedActionP a θ ≤ 1 := by linarith
  have hprod := mul_le_mul (mul_le_mul ha2 hp1 hp (by norm_num : (0:ℝ) ≤ 3^2)) hq1 hq (by positivity)
  unfold tiltedVariance
  linarith only [hi,hprod]

theorem tilted_weighted_mid_pointwise (a θ u : ℝ) {n : ℕ}
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hu : |u| ≤ tiltedStandardDeviation a θ n) :
    weightedTiltedSpectrum a θ n u ≤ |u| *Real.exp (-u^2/52) := by
  let s := tiltedStandardDeviation a θ n
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ1
  have hξ : |u/s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hu
  have hf := centeredTiltedSum_small_frequency a θ hθ0 hθ1 n hξ
  have hs2 : s^2 = (n:ℝ)*tiltedVariance a θ :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (tiltedVariance_pos a θ hθ1).le)
  have hv := tiltedVariance_le_thirteen a θ ha hθ
  unfold weightedTiltedSpectrum
  rw [standardizedTiltedSum_charFun_nat]
  apply mul_le_mul_of_nonneg_left (hf.trans (Real.exp_le_exp.mpr ?_)) (abs_nonneg _)
  rw [div_pow]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 52)).2
  rw [show -(n:ℝ)*(u^2/s^2)/4*52 = (-13*(n:ℝ)*u^2)/s^2 by ring]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).2
  rw [hs2]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv))]

#print axioms tilted_weighted_outer_negative_integral
#print axioms tilted_weighted_mid_pointwise

private theorem integral_linear_gaussian_tail (L : ℝ) :
    (∫ x : ℝ in Ioi L, x*Real.exp (-x^2/52)) = 26*Real.exp (-L^2/52) := by
  let F := fun x : ℝ => -26*Real.exp (-x^2/52)
  have hD (x : ℝ) : HasDerivAt F (x*Real.exp (-x^2/52)) x := by
    have hx := (((hasDerivAt_id x).pow 2).neg.div_const 52).exp.const_mul (-26)
    convert hx using 1 <;> simp [F, id_eq] <;> ring
  have hI : IntegrableOn (fun x : ℝ => x*Real.exp (-x^2/52)) (Ioi L) := by
    have hh := integrable_rpow_mul_exp_neg_mul_sq (b:=1/52) (by norm_num) (s:=1) (by norm_num)
    have he (x : ℝ) : -((52:ℝ)⁻¹*x^2) = -x^2/52 := by ring
    simpa [he] using hh.integrableOn (s:=Ioi L)
  have hT : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    have hx : Filter.Tendsto (fun x : ℝ => -x^2/52) Filter.atTop Filter.atBot := by
      have hy := ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : (-1/52:ℝ) < 0))
      exact hy.congr' (Filter.Eventually.of_forall fun x => by ring)
    have hh := (Real.tendsto_exp_atBot.comp hx).const_mul (-26)
    simpa [F, Function.comp_def] using hh
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hD x) hI hT
  simpa [F] using h

theorem tilted_weighted_mid_positive_integral (a θ L : ℝ) {n : ℕ}
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (hL : 0 ≤ L) :
    (∫ u in Ioc L (tiltedStandardDeviation a θ n), weightedTiltedSpectrum a θ n u) ≤
      26*Real.exp (-L^2/52) := by
  let s := tiltedStandardDeviation a θ n
  let G := fun x : ℝ => x*Real.exp (-x^2/52)
  have hG : IntegrableOn G (Ioi L) := by
    have hh := integrable_rpow_mul_exp_neg_mul_sq (b:=1/52) (by norm_num) (s:=1) (by norm_num)
    have he (x : ℝ) : -((52:ℝ)⁻¹*x^2) = -x^2/52 := by ring
    simpa [G,he] using hh.integrableOn (s:=Ioi L)
  have hsset : Ioc L s ⊆ Ioi L := fun _ hx => hx.1
  have hG' := hG.mono_set hsset
  have hpt : ∀ᵐ u ∂((volume:Measure ℝ).restrict (Ioc L s)), weightedTiltedSpectrum a θ n u ≤ G u := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=L) (b:=s))] with u hu
    have hu0 : 0 ≤ u := hL.trans hu.1.le
    have h := tilted_weighted_mid_pointwise a θ u hn ha hθ0 hθ (by
      rw [abs_of_nonneg hu0]; exact hu.2)
    rw [abs_of_nonneg hu0] at h
    exact h
  have hF : IntegrableOn (weightedTiltedSpectrum a θ n) (Ioc L s) := by
    refine hG'.mono' (measurable_weightedTiltedSpectrum a θ n (by linarith)).aestronglyMeasurable ?_
    filter_upwards [hpt] with u hu
    unfold weightedTiltedSpectrum at hu ⊢
    rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  have hG0 : 0 ≤ᵐ[((volume:Measure ℝ).restrict (Ioi L))] G := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=L))] with x hx
    exact mul_nonneg (hL.trans hx.le) (Real.exp_nonneg _)
  calc
    _ ≤ ∫ u in Ioc L s, G u := integral_mono_ae hF hG' hpt
    _ ≤ ∫ u in Ioi L, G u := setIntegral_mono_set hG hG0 (Filter.Eventually.of_forall hsset)
    _ = _ := integral_linear_gaussian_tail L

#print axioms tilted_weighted_mid_positive_integral
end StrongMaximalEndpoint
