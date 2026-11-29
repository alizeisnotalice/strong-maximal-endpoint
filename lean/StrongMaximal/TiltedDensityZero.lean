import StrongMaximal.TiltedPhysicalDerivative

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

noncomputable def tiltedFourierError (a θ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ‖charFun (standardizedTiltedSum a θ n) u -
    (Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖

theorem measurable_tiltedFourierError (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    Measurable (tiltedFourierError a θ n) := by
  letI := standardizedTiltedSum_probability a θ n hθ
  unfold tiltedFourierError tiltedCubicPhase
  exact (measurable_charFun.sub (by fun_prop)).norm

theorem tiltedFourierError_numeric (a θ u : ℝ) {n : ℕ}
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hu : u ∈ numericTiltedBand n) :
    tiltedFourierError a θ n u ≤
      Real.exp (-u^2/2)*((2122*|u|^4+(1849/36:ℝ)*|u|^6)/(n:ℝ)) := by
  obtain ⟨h1,h2,h3⟩ := hu
  by_cases h0 : u=0
  · subst u
    letI := standardizedTiltedSum_probability a θ n (by linarith)
    simp [tiltedFourierError, tiltedCubicPhase, charFun_zero]
  · apply le_of_mul_le_mul_left _ (abs_pos.2 h0)
    simpa only [tiltedFourierError, mul_assoc] using
      standardizedTiltedSum_first_weight_numeric a θ u hn ha hθ0 hθ h1 h2 h3

theorem tiltedFourierError_integral_central (a θ : ℝ) {n : ℕ}
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff n) :
    let C := Icc (-1:ℝ) 1
    IntegrableOn (tiltedFourierError a θ n) C ∧
    (∫ u in C, tiltedFourierError a θ n u) ≤ 50000/(n:ℝ) := by
  let C := Icc (-1:ℝ) 1
  let K := (2200:ℝ)/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hC : MeasurableSet C := measurableSet_Icc
  have hc : IntegrableOn (fun _ : ℝ => K) C := integrableOn_const (by
    unfold C; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hpt : ∀ᵐ u ∂((volume:Measure ℝ).restrict C), tiltedFourierError a θ n u ≤ K := by
    filter_upwards [ae_restrict_mem hC] with u hu
    have ha1 : |u| ≤ 1 := abs_le.mpr hu
    have h := tiltedFourierError_numeric a θ u hn ha hθ0 hθ
      (tilted_growing_band_subset n hn (ha1.trans hL))
    have h4 := pow_le_pow_left₀ (abs_nonneg u) ha1 4
    have h6 := pow_le_pow_left₀ (abs_nonneg u) ha1 6
    simp only [one_pow] at h4 h6
    have he : Real.exp (-u^2/2) ≤ 1 :=
      (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg u] : -u^2/2≤0)).trans_eq Real.exp_zero
    have hp : (2122*|u|^4+(1849/36:ℝ)*|u|^6)/(n:ℝ) ≤ K := by
      unfold K
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith only [h4,h6]
    exact h.trans ((mul_le_mul he hp (by positivity) zero_le_one).trans_eq (one_mul _))
  have hF : IntegrableOn (tiltedFourierError a θ n) C := by
    refine hc.mono' (measurable_tiltedFourierError a θ n (by linarith)).aestronglyMeasurable ?_
    filter_upwards [hpt] with u hu
    unfold tiltedFourierError at hu ⊢
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨hF,?_⟩
  calc
    _ ≤ ∫ _ in C, K := integral_mono_ae hF hc hpt
    _ = 4400/(n:ℝ) := by
      unfold C K
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hn'.le

set_option maxHeartbeats 150000 in
theorem tiltedFourierError_whole (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3)) :
    let n := m+3
    let L := numericTiltedCutoff n
    let s := tiltedStandardDeviation a θ n
    Integrable (tiltedFourierError a θ n) ∧
    (∫ u, tiltedFourierError a θ n u) ≤
      90000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+1156*Real.exp (-L^2/4) := by
  let n := m+3
  let L := numericTiltedCutoff n
  let s := tiltedStandardDeviation a θ n
  let C := Icc (-1:ℝ) 1
  let F := tiltedFourierError a θ n
  let W := weightedTiltedFourierError a θ n
  have hW : Integrable W := weightedTiltedFourierError_integrable a θ m ha hθ0 hθ
  have hC : MeasurableSet C := measurableSet_Icc
  have ht : ∀ᵐ u ∂((volume:Measure ℝ).restrict Cᶜ), F u ≤ W u := by
    filter_upwards [ae_restrict_mem hC.compl] with u hu
    have h : 1 < |u| := lt_of_not_ge (fun h => hu (abs_le.mp h))
    have hn : 0 ≤ F u := norm_nonneg _
    have he : W u = |u| * F u := rfl
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h.le hn
  have hI : IntegrableOn F Cᶜ := by
    refine hW.integrableOn.mono' (measurable_tiltedFourierError a θ n (by linarith)).aestronglyMeasurable ?_
    filter_upwards [ht] with u hu
    unfold F tiltedFourierError at hu ⊢
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨hFc,hCc⟩ := tiltedFourierError_integral_central a θ (n:=n) (by unfold n; omega) ha hθ0 hθ hL
  have hF : Integrable F := by
    rw [← integrableOn_univ, ← union_compl_self C]
    exact hFc.union hI
  refine ⟨hF, ?_⟩
  change (∫ u, F u) ≤ 90000/(n:ℝ)+52*Real.exp (-L^2/52)+
    2*(1/Real.sqrt 2)^m*s^2+1156*Real.exp (-L^2/4)
  rw [← integral_add_compl hC hF]
  have hz : (∫ u in Cᶜ, F u) ≤ (∫ u, W u) :=
    (integral_mono_ae hI hW.integrableOn ht).trans
      (setIntegral_le_integral hW (Filter.Eventually.of_forall (weightedTiltedFourierError_nonnegative a θ n)))
  have hw := tilted_weighted_whole_line a θ m ha hθ0 hθ
  change (∫ u, W u) ≤ 40000/(n:ℝ)+52*Real.exp (-L^2/52)+
    2*(1/Real.sqrt 2)^m*s^2+1156*Real.exp (-L^2/4) at hw
  exact (add_le_add hCc (hz.trans hw)).trans_eq (by ring)

#print axioms tiltedFourierError_integral_central
#print axioms tiltedFourierError_whole
end StrongMaximalEndpoint
