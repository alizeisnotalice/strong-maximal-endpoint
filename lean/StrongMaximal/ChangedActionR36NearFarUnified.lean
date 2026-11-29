import StrongMaximal.ChangedActionR36NearAffine

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 3200000 in
/-- Near curvature and remote exclusion use the same predecessor spatial
budgets. The finite-terminal slope d at the successor is left exact. -/
theorem R36_all_action_comparisons_from_spatial (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    {N : ℕ} (hN : 0<N) (ha : 0≤a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r δ ε d d₀ B L : ℝ) (hδ : 0<δ) (hδ' : δ≤1)
    (hd : 0<d) (hd₀ : 0<d₀) (hB : 0≤B) (hL : 0≤L)
    (hμ₀ : δ≤μ) (hμ₁ : μ+δ≤3)
    (hcoef : ∀ c∈Icc (μ-δ) (μ+δ), (1-ε/2)*actionP a≤R36_actionCurvatureMain c)
    (hNear : μ-R36_farMeanBudget δ/2≤actionMean a)
    (hFar : 16*R41_doobMomentPolyConst*(B+L)≤(R36_farMeanBudget δ/2)*d₀)
    (hSpend : (8*R41_doobMomentPolyConst+12*Real.exp (3/8))*(B+L)+5*|d-d₀|≤(ε/2)*actionP a*d) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    deriv v r= -d₀ →
    (∀ x≤r, |deriv (deriv v) x|≤B*Real.exp ((1/8:ℝ)*(r-x))) →
    (∀ x≤r, DifferentiableAt ℝ F x ∧ |deriv F x|≤L*Real.exp ((1/8:ℝ)*(r-x))) →
    (∀ c∈Ioo (μ-δ) (μ+δ), actionP c*((2*actionP c-1)*(K c-V (r-c))+deriv V (r-c)) ≤
      -((1-ε)*actionP a*d)) ∧
    (∀ c≥0, c∉Icc (μ-δ) (μ+δ) → K c≤K a) := by
  intro t v F V K hD hV hF
  have ht : 2≤t := by unfold t; omega
  constructor
  · intro c hc
    have hz : 0≤c := by linarith only [hc.1,hμ₀]
    have h3 : c≤3 := hc.2.le.trans hμ₁
    have hP₀ := (actionP_pos c).le
    have hP₁ := actionP_le_one c
    have hm : |actionMean c-c|≤4 := by
      unfold actionMean
      have h₀ := mul_nonneg hz hP₀
      have h₁ := mul_le_mul_of_nonneg_left hP₁ hz
      exact abs_le.mpr ⟨by nlinarith only [h₀,h3],by nlinarith only [h₁]⟩
    let E₀ := (8*R41_doobMomentPolyConst+9*Real.exp (3/8))*(B+L)+4*|d-d₀|
    let E₁ := 3*Real.exp (3/8)*(B+L)+|d-d₀|
    have hE₀ : 0≤E₀ := by unfold E₀; positivity [R41_doobMomentPolyConst_pos]
    have hE₁ : 0≤E₁ := by unfold E₁; positivity
    have he : E₀+E₁=(8*R41_doobMomentPolyConst+12*Real.exp (3/8))*(B+L)+5*|d-d₀| := by
      unfold E₀ E₁
      ring
    have hE := R36_near_spatial_from_affine a μ ℓ α s ha hμ hN ht r c d₀ d B L hz h3 hB hL hD hV hF
    have H := R36_near_curvature_from_spatial_errors a μ ℓ α s hN ha ha' hμ n hn r c d ε E₀ E₁ hd hE₀ hE₁
      (hcoef c ⟨hc.1.le,hc.2.le⟩) (by rwa [he])
    exact (H (hE.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))) hE.2).2
  · intro c hc hx
    have hg : δ≤|c-μ| := by
      by_contra h
      have H := abs_lt.mp (lt_of_not_ge h)
      exact hx ⟨by linarith only [H.1],by linarith only [H.2]⟩
    exact R36_actual_far_of_small_spatial_errors a μ ℓ α s ha hμ hN ht r δ d₀ B L hδ hδ' hd₀
      hB hL hNear hFar hD hV hF c hc hg

#print axioms R36_all_action_comparisons_from_spatial
end StrongMaximalEndpoint
