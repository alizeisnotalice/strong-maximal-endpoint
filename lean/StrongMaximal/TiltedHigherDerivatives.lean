import StrongMaximal.TiltedHigherWhole
import StrongMaximal.HigherDerivativeFourier
import StrongMaximal.TiltedOrderZeroInversion

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

set_option maxHeartbeats 300000 in
/-- All finite spatial orders under a single exact theorem; j+2≤n supplies
the integrable tail, n≥3 supplies the checked continuous actual density. -/
theorem actualTiltedStandardizedDensity_higher_error (a θ : ℝ) (p j : ℕ)
    (hj : j+2 ≤ p+3) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let f := fun x => actualTiltedStandardizedDensity a θ (p+2) x -
      edgeRef (tiltedSkewness a θ n) x
    ContDiff ℝ j f ∧ ∀ x,
      |iteratedDeriv j f x| ≤ tiltedOrderBudget a θ (n-(j+2)) j/(2*Real.pi) := by
  let n := p+3
  let g := actualTiltedStandardizedDensity a θ (p+2)
  let κ := tiltedSkewness a θ n
  let f := fun x : ℝ => g x-edgeRef κ x
  let c := -2*Real.pi
  let F := 𝓕 (fun x : ℝ => (f x:ℂ))
  have hθ1 : θ < 1 := by linarith
  have hk : 0 < p+2 := by omega
  have hg : Integrable g := actualTiltedStandardizedDensity_integrable a θ hk hθ1
  have hGc : Continuous g := actualTiltedStandardizedDensity_continuous a θ hk
  have hB : Integrable (edgeRef κ) := by
    unfold edgeRef
    exact (integrable_gaussianPDFReal 0 1).sub (edgeG3_integrable.const_mul _)
  have hBc : Continuous (edgeRef κ) := by
    unfold edgeRef edgeG3
    have H : Continuous edgeG := continuous_iff_continuousAt.mpr (fun x => (edgeG_hasDerivAt x).continuousAt)
    exact H.sub (continuous_const.mul ((by fun_prop : Continuous (fun x : ℝ => 3*x-x^3)).mul H))
  have hf : Integrable f := hg.sub hB
  have hfc : Continuous f := hGc.sub hBc
  have hFour (u : ℝ) : ‖F u‖ = tiltedFourierError a θ n (c*u) :=
    tiltedOrderZero_fourier_match a θ p hθ1 u
  have hc : c ≠ 0 := by unfold c; linarith [Real.pi_pos]
  have hcp : 0 < |c| := abs_pos.2 hc
  have hcp' : |c| = 2*Real.pi := by unfold c; rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
  have hres (k : ℕ) (hjk : k ≤ j) :
      Integrable (tiltedOrderError a θ n k) ∧
      (∫ u, tiltedOrderError a θ n k u) ≤ tiltedOrderBudget a θ (n-(k+2)) k := by
    have h := tiltedOrderError_whole_line a θ (n-(k+2)) k ha hθ0 hθ
    have he : n-(k+2)+(k+2)=n := by unfold n; omega
    rwa [he] at h
  have hfscale (k : ℕ) (u : ℝ) :
      |u|^k * ‖F u‖ = (|c|^k)⁻¹ * tiltedOrderError a θ n k (c*u) := by
    have hcq : |c|^k ≠ 0 := pow_ne_zero _ hcp.ne'
    rw [hFour]
    let z := tiltedFourierError a θ n (c*u)
    change |u|^k*z = (|c|^k)⁻¹*(|c*u|^k*z)
    rw [abs_mul c u,mul_pow]
    calc
      _ = ((|c|^k)⁻¹*|c|^k)*(|u|^k*z) := by rw [inv_mul_cancel₀ hcq,one_mul]
      _ = _ := by simp only [mul_assoc]
  have hFW (k : ℕ) (hjk : k ≤ j) : Integrable (fun u : ℝ => |u|^k * ‖F u‖) := by
    simp_rw [hfscale]
    exact ((hres k hjk).1.comp_mul_left' hc).const_mul _
  obtain ⟨hC,hbound⟩ := real_iterated_bound_of_fourier_weights hfc hf j hFW
  refine ⟨hC,?_⟩
  intro x
  have hb := hbound x
  change |iteratedDeriv j f x| ≤ (2*Real.pi)^j*(∫ u, |u|^j * ‖F u‖) at hb
  refine hb.trans ?_
  simp_rw [hfscale]
  rw [integral_const_mul, Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,hcp']
  have heq (gI : ℝ) : (2*Real.pi)^j * (((2*Real.pi)^j)⁻¹ * ((2*Real.pi)⁻¹*gI)) =
      gI/(2*Real.pi) := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity : 2*Real.pi ≠ 0)),one_mul]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (hres j le_rfl).2 (by positivity)

theorem actualCenteredTiltedDensity_higher_error (a θ : ℝ) (p j : ℕ)
    (hj : j+2 ≤ p+3) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let s := tiltedStandardDeviation a θ n
    let f := fun x => actualCenteredTiltedDensity a θ (p+2) x -
      s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s)
    ContDiff ℝ j f ∧ ∀ x,
      |iteratedDeriv j f x| ≤ tiltedOrderBudget a θ (n-(j+2)) j/(2*Real.pi*s^(j+1)) := by
  let n := p+3
  let s := tiltedStandardDeviation a θ n
  let f := fun x => actualTiltedStandardizedDensity a θ (p+2) x -
    edgeRef (tiltedSkewness a θ n) x
  let g := fun x => actualCenteredTiltedDensity a θ (p+2) x -
    s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  obtain ⟨hf,hb⟩ := actualTiltedStandardizedDensity_higher_error a θ p j hj ha hθ0 hθ
  have hFc : ContDiff ℝ j (fun x : ℝ => f (s⁻¹*x)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have he : g = fun x : ℝ => s⁻¹*f (s⁻¹*x) := by
    funext x
    unfold g actualCenteredTiltedDensity f
    change s⁻¹*actualTiltedStandardizedDensity a θ (p+2) (x/s)-
      s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s) = _
    rw [show x/s=s⁻¹*x by ring]
    ring
  change ContDiff ℝ j g ∧ ∀ x, |iteratedDeriv j g x| ≤ _
  refine ⟨by rw [he]; exact contDiff_const.mul hFc,?_⟩
  intro x
  rw [he, iteratedDeriv_const_mul _ hFc.contDiffAt, iteratedDeriv_comp_const_mul hf,
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg (pow_nonneg (inv_pos.mpr hs).le _)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb (s⁻¹*x))
      (pow_nonneg (inv_pos.mpr hs).le j)) (inv_pos.mpr hs).le
  refine h.trans_eq ?_
  let K := tiltedOrderBudget a θ (n-(j+2)) j
  change s⁻¹*(s⁻¹^j*(K/(2*Real.pi))) = K/(2*Real.pi*s^(j+1))
  rw [inv_pow, pow_succ]
  field_simp [hs.ne', Real.pi_ne_zero]

#print axioms actualTiltedStandardizedDensity_higher_error
#print axioms actualCenteredTiltedDensity_higher_error
end StrongMaximalEndpoint
