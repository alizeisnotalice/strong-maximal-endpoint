import StrongMaximal.TiltedDensityZero

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

theorem real_value_bound_of_fourier {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 (fun x : ℝ => (f x:ℂ)))) (x : ℝ) :
    |f x| ≤ ∫ u, ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖ := by
  have hind := congrFun ((Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq hf.ofReal hF) x
  rw [Real.fourierInv_eq_fourier_neg] at hind
  change 𝓕 (𝓕 (fun x : ℝ => (f x:ℂ))) (-x) = (f x:ℂ) at hind
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hind]
  exact Real.norm_fourier_le_integral_norm _ _

theorem tiltedOrderZero_fourier_match (a θ : ℝ) (m : ℕ) (hθ : θ < 1)
    (u : ℝ) :
    let g := actualTiltedStandardizedDensity a θ (m+2)
    let κ := tiltedSkewness a θ (m+3)
    ‖𝓕 (fun x : ℝ => ((g x-edgeRef κ x:ℝ):ℂ)) u‖ =
      tiltedFourierError a θ (m+3) (-2*Real.pi*u) := by
  let n := m+3
  let g := actualTiltedStandardizedDensity a θ (m+2)
  let κ := tiltedSkewness a θ n
  let c := -2*Real.pi*u
  let H := charFun (standardizedTiltedSum a θ n) c -
    (Real.exp (-c^2/2):ℂ)*(1+tiltedCubicPhase a θ n c)
  have hn : 0 < n := by unfold n; omega
  have hk : 0 < m+2 := by omega
  have hg : Integrable g := actualTiltedStandardizedDensity_integrable a θ hk hθ
  have hB : Integrable (edgeRef κ) := by
    unfold edgeRef
    exact (integrable_gaussianPDFReal 0 1).sub (edgeG3_integrable.const_mul _)
  have he : (fun x : ℝ => ((g x-edgeRef κ x:ℝ):ℂ)) =
      fun x : ℝ => (g x:ℂ)-(edgeRef κ x:ℂ) := by
    funext x; exact Complex.ofReal_sub _ _
  have hG : 𝓕 (fun x : ℝ => (g x:ℂ)) u = charFun (standardizedTiltedSum a θ n) c :=
    actualTiltedStandardizedDensity_fourier a θ hk hθ u
  have hκ : (κ:ℂ)*((c:ℂ)*Complex.I)^3/6 = tiltedCubicPhase a θ n c := by
    unfold κ tiltedSkewness tiltedCubicPhase
    push_cast
    have hs : (tiltedStandardDeviation a θ n:ℂ) ≠ 0 := by
      exact_mod_cast (tiltedStandardDeviation_pos a θ hn hθ).ne'
    field_simp [hs] <;> ring
  have hR : 𝓕 (fun x : ℝ => (edgeRef κ x:ℂ)) u =
      (Real.exp (-c^2/2):ℂ)*(1+tiltedCubicPhase a θ n c) := by
    have h := edgeRef_fourier κ u
    change _ = (Real.exp (-(c^2/2)):ℂ)*(1+(κ:ℂ)*((c:ℂ)*Complex.I)^3/6) at h
    rw [show -(c^2/2) = -c^2/2 by ring, hκ] at h
    exact h
  have hsub : 𝓕 (fun x : ℝ => (g x:ℂ)) u - 𝓕 (fun x : ℝ => (edgeRef κ x:ℂ)) u = H :=
    congrArg₂ (· - ·) hG hR
  have hF : 𝓕 (fun x : ℝ => ((g x-edgeRef κ x:ℝ):ℂ)) u = H :=
    (congrArg (fun p : ℝ → ℂ => 𝓕 p u) he).trans ((realFourier_sub hg.ofReal hB.ofReal u).trans hsub)
  exact congrArg norm hF

/-- The actual physical tilted density is uniformly close, in value,
to its signed Edgeworth reference with explicit Fourier budget. -/
theorem actualCenteredTiltedDensity_value_error (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3)) (x : ℝ) :
    let n := m+3
    let L := numericTiltedCutoff n
    let s := tiltedStandardDeviation a θ n
    |actualCenteredTiltedDensity a θ (m+2) x -
      s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s)| ≤
      (90000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+
        1156*Real.exp (-L^2/4))/(2*Real.pi*s) := by
  let n := m+3
  let s := tiltedStandardDeviation a θ n
  let L := numericTiltedCutoff n
  let g := actualTiltedStandardizedDensity a θ (m+2)
  let κ := tiltedSkewness a θ n
  let f := fun x : ℝ => g x-edgeRef κ x
  let W := tiltedFourierError a θ n
  let c := -2*Real.pi
  have hθ1 : θ < 1 := by linarith
  have hk : 0 < m+2 := by omega
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ1
  have hg : Integrable g := actualTiltedStandardizedDensity_integrable a θ hk hθ1
  have hGc : Continuous g := actualTiltedStandardizedDensity_continuous a θ hk
  have hB : Integrable (edgeRef κ) := by
    unfold edgeRef
    exact (integrable_gaussianPDFReal 0 1).sub (edgeG3_integrable.const_mul _)
  have hBc : Continuous (edgeRef κ) := by
    unfold edgeRef edgeG3
    have H : Continuous edgeG := continuous_iff_continuousAt.mpr (fun x => (edgeG_hasDerivAt x).continuousAt)
    exact H.sub (continuous_const.mul ((by fun_prop : Continuous (fun x : ℝ => 3*x-x^3)).mul H))
  obtain ⟨hW,hw⟩ := tiltedFourierError_whole a θ m ha hθ0 hθ hL
  have hc : c ≠ 0 := by unfold c; linarith [Real.pi_pos]
  have hcabs : |c| = 2*Real.pi := by unfold c; rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
  have hfour (u : ℝ) : ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖ = W (c*u) :=
    tiltedOrderZero_fourier_match a θ m hθ1 u
  have hf : Integrable f := hg.sub hB
  have hfc : Continuous f := hGc.sub hBc
  have hFF : Integrable (𝓕 (fun x : ℝ => (f x:ℂ))) := by
    have hh : Integrable (fun u => W (c*u)) := hW.comp_mul_left' hc
    have hfC : Integrable (fun x : ℝ => (f x:ℂ)) := hf.ofReal
    have hmeas : AEStronglyMeasurable (𝓕 (fun x : ℝ => (f x:ℂ))) (volume:Measure ℝ) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hfC).aestronglyMeasurable
    exact hh.mono' hmeas (Filter.Eventually.of_forall (fun u => (hfour u).le))
  have hb := real_value_bound_of_fourier hfc hf hFF (x/s)
  change |f (x/s)| ≤ _ at hb
  have hb' : |f (x/s)| ≤ (∫ u, W u)/(2*Real.pi) := by
    refine hb.trans_eq ?_
    simp_rw [hfour]
    rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, hcabs]
    ring
  change |s⁻¹*g (x/s)-s⁻¹*edgeRef κ (x/s)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  refine (mul_le_mul_of_nonneg_left
    (hb'.trans (div_le_div_of_nonneg_right hw (by positivity))) (inv_pos.mpr hs).le).trans_eq ?_
  let B := 90000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+1156*Real.exp (-L^2/4)
  change s⁻¹*(B/(2*Real.pi)) = B/(2*Real.pi*s)
  field_simp [hs.ne', Real.pi_ne_zero]

#print axioms real_value_bound_of_fourier
#print axioms actualCenteredTiltedDensity_value_error
end StrongMaximalEndpoint
