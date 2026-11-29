import StrongMaximal.TiltedPhysicalDensity
import ActualDensityFourier
import EdgeworthReference
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform ENNReal

private theorem real_fourier_unweighted_integrable {f : ℝ → ℂ}
    (hf : Integrable f) (hw : Integrable (fun u : ℝ => ‖u‖ * ‖𝓕 f u‖)) :
    Integrable (𝓕 f) := by
  let C := ∫ x, ‖f x‖
  let A : Set ℝ := Icc (-1) 1
  let b := A.indicator (fun _ : ℝ => C)
  have hb : Integrable b := (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
    IntegrableOn (fun _ : ℝ => C) A).integrable_indicator measurableSet_Icc
  have hG : Integrable (fun u : ℝ => b u+‖u‖ * ‖𝓕 f u‖) := hb.add hw
  refine hG.mono' ?_ ?_
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf).aestronglyMeasurable
  · filter_upwards with u
    by_cases hu : u ∈ A
    · rw [show b u = C from indicator_of_mem hu _]
      exact (Real.norm_fourier_le_integral_norm f u).trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · rw [show b u = 0 from indicator_of_notMem hu _, zero_add]
      have hu' : 1 ≤ ‖u‖ := by
        rw [Real.norm_eq_abs]
        apply le_of_not_ge
        intro h
        have hh := abs_le.mp h
        exact hu ⟨hh.1,hh.2⟩
      simpa using mul_le_mul_of_nonneg_right hu' (norm_nonneg (𝓕 f u))

/-- Quantitative first-derivative Fourier inversion in the 2π convention. -/
theorem real_deriv_bound_of_fourier_weight {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Integrable f)
    (hw : Integrable (fun u : ℝ => |u| * ‖𝓕 (fun x : ℝ => (f x : ℂ)) u‖)) (x : ℝ) :
    DifferentiableAt ℝ f x ∧ |deriv f x| ≤
      2*Real.pi*(∫ u : ℝ, |u| * ‖𝓕 (fun x : ℝ => (f x : ℂ)) u‖) := by
  let g := fun x : ℝ => (f x : ℂ)
  let F := 𝓕 g
  have hg : Integrable g := hf.ofReal
  have hgc : Continuous g := Complex.continuous_ofReal.comp hc
  have hw' : Integrable (fun u : ℝ => u • F u) := by
    refine hw.mono' ?_ ?_
    · have hF : Continuous F := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
      exact (continuous_id.smul hF).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by rw [norm_smul, Real.norm_eq_abs]
  have hF : Integrable F := real_fourier_unweighted_integrable hg (by simpa [Real.norm_eq_abs] using hw)
  have hinv : (fun v : ℝ => (𝓕 F) (-v)) = g := by
    funext v
    rw [← Real.fourierInv_eq_fourier_neg]
    exact congrFun (hgc.fourierInv_fourier_eq hg hF) v
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
  have hh := (Real.hasDerivAt_fourier hF hw' (-x)).scomp x hneg
  let W := fun u : ℝ => (-2*Real.pi*Complex.I*u) • F u
  have hd : HasDerivAt g (-(𝓕 W) (-x)) x := by
    rw [← hinv]
    convert hh using 1 <;> simp [W, Function.comp_def]
  have hr : HasDerivAt f (-(𝓕 W) (-x)).re x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    simpa [g, Function.comp_def] using h
  refine ⟨hr.differentiableAt, ?_⟩
  rw [hr.deriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_neg]
  calc
    _ ≤ ∫ u, ‖W u‖ := Real.norm_fourier_le_integral_norm W (-x)
    _ = _ := by
      unfold W
      simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        rw [show ‖(-2:ℂ)‖=2 by norm_num,
          abs_of_pos Real.pi_pos]
        ring

#print axioms real_deriv_bound_of_fourier_weight

theorem actualTiltedStandardizedDensity_integrable (a θ : ℝ) {k : ℕ}
    (hk : 0 < k) (hθ : θ < 1) : Integrable (actualTiltedStandardizedDensity a θ k) := by
  letI := standardizedTiltedSum_probability a θ (k+1) hθ
  refine ⟨(actualTiltedStandardizedDensity_continuous a θ hk).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (actualTiltedStandardizedDensity_nonneg a θ k hθ _)]
  have h := congrArg (fun m : Measure ℝ => m univ)
    (standardizedTiltedSum_actual_density a θ hk hθ)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

theorem actualTiltedStandardizedDensity_fourier (a θ : ℝ) {k : ℕ}
    (hk : 0 < k) (hθ : θ < 1) (v : ℝ) :
    𝓕 (fun x : ℝ => (actualTiltedStandardizedDensity a θ k x : ℂ)) v =
      charFun (standardizedTiltedSum a θ (k+1)) (-2*Real.pi*v) := by
  rw [standardizedTiltedSum_actual_density a θ hk hθ]
  exact density_charFun (actualTiltedStandardizedDensity_continuous a θ hk).measurable
    (actualTiltedStandardizedDensity_nonneg a θ k hθ) v

noncomputable def tiltedSkewness (a θ : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*tiltedThird a θ/(tiltedStandardDeviation a θ n)^3

private theorem tiltedSkewness_phase (a θ u : ℝ) (n : ℕ) (hn : 0 < n) (hθ : θ < 1) :
    (tiltedSkewness a θ n:ℂ)*((u:ℂ)*Complex.I)^3/6 = tiltedCubicPhase a θ n u := by
  unfold tiltedSkewness tiltedCubicPhase
  push_cast
  have hs : (tiltedStandardDeviation a θ n:ℂ) ≠ 0 := by
    exact_mod_cast (tiltedStandardDeviation_pos a θ hn hθ).ne'
  field_simp [hs] <;> ring

set_option maxHeartbeats 250000 in
theorem actualTiltedDensity_deriv_error (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (x : ℝ) :
    let n := m+3
    let L := numericTiltedCutoff n
    let s := tiltedStandardDeviation a θ n
    let f := fun x => actualTiltedStandardizedDensity a θ (m+2) x -
      edgeRef (tiltedSkewness a θ n) x
    DifferentiableAt ℝ f x ∧ |deriv f x| ≤
      (40000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+
        1156*Real.exp (-L^2/4))/(2*Real.pi) := by
  let n := m+3
  let L := numericTiltedCutoff n
  let s := tiltedStandardDeviation a θ n
  let κ := tiltedSkewness a θ n
  let g := actualTiltedStandardizedDensity a θ (m+2)
  let f := fun x : ℝ => g x-edgeRef κ x
  let W := weightedTiltedFourierError a θ n
  let c := -2*Real.pi
  have hθ1 : θ < 1 := by linarith
  have hn : 0 < n := by unfold n; omega
  have hk : 0 < m+2 := by omega
  have hg : Integrable g := actualTiltedStandardizedDensity_integrable a θ hk hθ1
  have hGc : Continuous g := actualTiltedStandardizedDensity_continuous a θ hk
  have hB : Integrable (edgeRef κ) := by
    unfold edgeRef
    exact (integrable_gaussianPDFReal 0 1).sub (edgeG3_integrable.const_mul _)
  have hBc : Continuous (edgeRef κ) := by
    unfold edgeRef edgeG3
    have H : Continuous edgeG := continuous_iff_continuousAt.mpr (fun x => (edgeG_hasDerivAt x).continuousAt)
    exact H.sub (continuous_const.mul ((by fun_prop : Continuous (fun x : ℝ => 3*x-x^3)).mul H))
  have hW : Integrable W := weightedTiltedFourierError_integrable a θ m ha hθ0 hθ
  have hc : c ≠ 0 := by unfold c; linarith [Real.pi_pos]
  have hcabs : |c| = 2*Real.pi := by unfold c; rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
  have hfour (u : ℝ) : |u| * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖ = |c|⁻¹ * W (c*u) := by
    let H := charFun (standardizedTiltedSum a θ n) (c*u) -
      (Real.exp (-(c*u)^2/2):ℂ)*(1+tiltedCubicPhase a θ n (c*u))
    have heq : (fun x : ℝ => (f x:ℂ)) = fun x : ℝ => (g x:ℂ)-(edgeRef κ x:ℂ) := by
      funext z
      unfold f
      rw [Complex.ofReal_sub]
    have hgF : 𝓕 (fun x : ℝ => (g x:ℂ)) u = charFun (standardizedTiltedSum a θ n) (c*u) :=
      actualTiltedStandardizedDensity_fourier a θ hk hθ1 u
    have hrF : 𝓕 (fun x : ℝ => (edgeRef κ x:ℂ)) u =
         (Real.exp (-(c*u)^2/2):ℂ)*(1+tiltedCubicPhase a θ n (c*u)) := by
      have h := edgeRef_fourier κ u
      change _ = (Real.exp (-((c*u)^2/2)):ℂ)*(1+(κ:ℂ)*(((c*u:ℝ):ℂ)*Complex.I)^3/6) at h
      rw [show -((c*u)^2/2) = -(c*u)^2/2 by ring, tiltedSkewness_phase a θ (c*u) n hn hθ1] at h
      exact h
    have hsub : 𝓕 (fun x : ℝ => (g x:ℂ)) u -
        𝓕 (fun x : ℝ => (edgeRef κ x:ℂ)) u = H :=
      congrArg₂ (· - ·) hgF hrF
    have hfF : 𝓕 (fun x : ℝ => (f x:ℂ)) u = H :=
      (congrArg (fun p : ℝ → ℂ => 𝓕 p u) heq).trans
        ((realFourier_sub hg.ofReal hB.ofReal u).trans hsub)
    change |u| * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖ = |c|⁻¹*(|c*u| * ‖H‖)
    exact (congrArg (fun v : ℂ => |u| * ‖v‖) hfF).trans (by
        rw [abs_mul c u]
        have hC : |c|⁻¹*|c| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hc)
        calc
          _ = (|c|⁻¹*|c|)*(|u| * ‖H‖) := by rw [hC, one_mul]
          _ = _ := by simp only [mul_assoc])
  have hFW : Integrable (fun u : ℝ => |u| * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖) := by
    simp_rw [hfour]
    exact (hW.comp_mul_left' hc).const_mul _
  obtain ⟨hd,hbound⟩ := real_deriv_bound_of_fourier_weight (hGc.sub hBc) (hg.sub hB) hFW x
  refine ⟨hd,hbound.trans ?_⟩
  change (2*Real.pi)*(∫ u : ℝ, |u| * ‖𝓕 (fun x : ℝ => (f x:ℂ)) u‖) ≤ _
  simp_rw [hfour]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, hcabs]
  have heq : (2*Real.pi)*((2*Real.pi)⁻¹*((2*Real.pi)⁻¹*(∫ u, W u))) =
      (∫ u, W u)/(2*Real.pi) := by
    field_simp [Real.pi_ne_zero]
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact tilted_weighted_whole_line a θ m ha hθ0 hθ

#print axioms actualTiltedStandardizedDensity_fourier
#print axioms actualTiltedDensity_deriv_error
end StrongMaximalEndpoint
