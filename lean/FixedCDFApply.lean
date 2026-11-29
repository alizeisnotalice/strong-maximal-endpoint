import FixedCDFWholeFrequency

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

theorem standardized_char_integrable {n : ℕ} (a : Fin n → ℝ) (hn : 2 ≤ n)
    (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (charFun (centeredScaledFixedLaw a c s)) := by
  have hg : Integrable (fun u : ℝ => (1+(u/s)^2)⁻¹) := by
    simpa only [div_eq_inv_mul] using integrable_inv_one_add_mul_sq (inv_ne_zero hs.ne')
  refine hg.mono' measurable_charFun.aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [centeredScaledFixedLaw_charFun_norm]
    let b := Real.sqrt (1+(u/s)^2)
    have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hb1 : 1 ≤ b := by
      unfold b
      exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    refine (fixedIncrementSum_charFun_norm_le a (u/s)).trans ?_
    have h : (1/b)^n ≤ (1/b)^2 :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hb1 hb.le) hn
    refine h.trans_eq ?_
    rw [div_pow, one_pow, one_div, show b^2=1+(u/s)^2 from Real.sq_sqrt (by positivity)]

theorem edgeCharacteristic_integrable (k : ℝ) : Integrable (edgeCharacteristic k) := by
  let G : ℝ → ℝ := fun u => Real.exp (-(u^2/2))*(1+|k| * |u|^3/6)
  have h0 := integrable_abs_pow_gaussian 0
  have h3 := (integrable_abs_pow_gaussian 3).const_mul (|k|/6)
  have hG : Integrable G := by
    convert h0.add h3 using 1
    funext u
    unfold G
    simp only [Pi.add_apply, pow_zero, one_mul]
    rw [show -(u^2/2)=-u^2/2 by ring]
    ring
  refine hG.mono' ?_ (Eventually.of_forall (edgeCharacteristic_norm_bound k))
  exact (show Continuous (edgeCharacteristic k) by unfold edgeCharacteristic; fun_prop).aestronglyMeasurable

private theorem frequency_error_rescale {n : ℕ} (a : Fin n → ℝ) (c s k v : ℝ) :
    ‖edgeFrequencyError a c s k (-v)‖/(2*Real.pi*|v|) =
      (‖charFun (centeredScaledFixedLaw a c s) ((2*Real.pi)*v) -
      edgeCharacteristic k ((2*Real.pi)*v)‖/|((2*Real.pi)*v)|) := by
  have hp : 0 < 2*Real.pi := by positivity
  unfold edgeFrequencyError
  rw [show -2*Real.pi*(-v) = (2*Real.pi)*v by ring, abs_mul, abs_of_pos hp]

set_option maxHeartbeats 900000 in
theorem actual_fixed_Edgeworth_uniform {n : ℕ} (hn : 0 < n)
    (a : Fin (n+1) → ℝ) (ha : ∀ i, |a i| ≤ 3) (z : ℝ) :
    let N := n+1
    let L := numericTiltedCutoff N
    let s := Real.sqrt (∑ i, fourierVar (a i))
    let c := ∑ i, fourierMean (a i)
    let k := (∑ i, fourierK3 (a i))/s^3
    1 ≤ L → L ≤ s →
    |(centeredScaledFixedLaw a c s (Iic z)).toReal -
     ((∫ x in Iic z, edgeG x) - k/6*edgeG2 z)| ≤
      9000/(N:ℝ) + 2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) +
        Real.exp (-L^2/4)*gaussianResidualTailMass := by
  let N := n+1
  let L := numericTiltedCutoff N
  let s := Real.sqrt (∑ i, fourierVar (a i))
  let c := ∑ i, fourierMean (a i)
  let k := (∑ i, fourierK3 (a i))/s^3
  let W := fixedCDFWeightedError a
  change 1 ≤ L → L ≤ s → _ 
  intro hL hLs
  have hn2 : 2 ≤ n+1 := by omega
  have hs : 0 < s := zero_lt_one.trans_le (hL.trans hLs)
  have hpi : 0 < 2*Real.pi := by positivity
  have hchar := standardized_char_integrable a hn2 c hs
  have href := edgeCharacteristic_integrable k
  have hFI : Integrable (edgeFrequencyError a c s k) := by
    let D : ℝ → ℂ := fun u => charFun (centeredScaledFixedLaw a c s) u - edgeCharacteristic k u
    have hD : Integrable D := hchar.sub href
    exact hD.comp_mul_left' (show -2*Real.pi ≠ 0 by linarith)
  have ⟨hW,hWi⟩ := fixedCDF_whole_frequency a ha hL hLs
  let P : ℝ → ℂ := fun v => edgeFrequencyError a c s k (-v) /
      (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))
  have hSpecMeas : Measurable (edgeFrequencyError a c s k) := by
    unfold edgeFrequencyError
    exact (measurable_charFun.comp (by fun_prop)).sub
      ((show Continuous (edgeCharacteristic k) by unfold edgeCharacteristic; fun_prop).measurable.comp
        (by fun_prop))
  have hPmeas : Measurable P := by
    unfold P
    exact (hSpecMeas.comp measurable_neg).div (by fun_prop)
  have hPn (v : ℝ) : ‖P v‖ = W ((2*Real.pi)*v) := by
    unfold P
    rw [norm_div]
    have hnm : ‖(-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))‖ = 2*Real.pi*|v| := by
      simp [norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnm, frequency_error_rescale]
    rfl
  have hPi : Integrable P := by
    have hx : Integrable (fun v : ℝ => W ((2*Real.pi)*v)) :=
      hW.comp_mul_left' hpi.ne'
    exact hx.mono' hPmeas.aestronglyMeasurable (Eventually.of_forall fun v => (hPn v).le)
  have hb := actualEdgeworthCDF_frequency_bound hn a c k hs z hFI hPi
  refine hb.trans ?_
  have heq :
      (∫ v : ℝ, ‖edgeFrequencyError a c s k (-v)‖/(2*Real.pi*|v|)) ≤ ∫ u, W u := by
    calc
      _ = ∫ v : ℝ, W ((2*Real.pi)*v) :=
        integral_congr_ae (Eventually.of_forall (frequency_error_rescale a c s k))
      _ ≤ _ := by
        rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hpi), smul_eq_mul]
        apply mul_le_of_le_one_left (integral_nonneg (fixedCDFWeightedError_nonneg a))
        exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  exact heq.trans hWi

#print axioms actual_fixed_Edgeworth_uniform
end StrongMaximalEndpoint
