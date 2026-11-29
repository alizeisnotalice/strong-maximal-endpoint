import StrongMaximal.ChangedActionBellmanEq17
import StrongMaximal.ChangedActionCubicCancellation

namespace StrongMaximalEndpoint
open scoped ENNReal

theorem R41_actionMean_quadratic_loss {c μ : ℝ} (hc : c≤3)
    (hμ : μ=1+Real.exp (-μ)) (hd : |c-μ|≤1) :
    (5/18*actionP 3)*(c-μ)^2≤μ-actionMean c := by
  let z := c-μ
  have hf := Real.exp_bound (n:=3) hd (by norm_num)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ] at hf
  norm_num at hf
  have h1 : |Real.exp z-1-z-z^2/2|≤ |z|^3*(2/9:ℝ) := by
    convert hf using 2 <;> ring
  have h2 : |z|^3≤z^2 := by
    rw [pow_succ,sq_abs]
    simpa using mul_le_mul_of_nonneg_left hd (sq_nonneg z)
  have E : (5/18:ℝ)*z^2≤Real.exp z-1-z := by
    linarith only [(abs_le.mp h1).1,h2]
  have hp : actionP 3≤actionP c := by
    unfold actionP
    exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hc])
  rw [actionMean_loss_exact hμ]
  change (5/18*actionP 3)*z^2≤actionP c*(Real.exp z-1-z)
  calc
    _ = actionP 3*((5/18)*z^2) := by ring
    _ ≤ actionP c*((5/18)*z^2) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left E (actionP_pos c).le

/-- Uniform quartic error for the actual real log-MGF throughout the compact band. -/
theorem R41_realMGF_cubic_uniform (a θ : ℝ) (ha : |a|≤3) (hθ : 0≤θ) (ht : θ≤1/12) :
    |actionLogMGF a θ-logMGFCubicJet a θ|≤(2107/2:ℝ)*θ^4 := by
  have h1 : |θ|≤1/2 := by rw [abs_of_nonneg hθ]; linarith
  have h2 : |a*θ|≤3*θ := by
    rw [abs_mul,abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_right ha hθ
  have h3 := actionLogMGF_cubic_remainder a θ h1 (h2.trans (by linarith))
  rw [abs_of_nonneg hθ] at h3
  have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 4)
    (show (0:ℝ)≤13 by norm_num)
  linarith only [h3,H,show (2107/2:ℝ)*θ^4=θ^4/2+13*(3*θ)^4 by ring]

set_option maxHeartbeats 650000 in
/-- True middle-action MGF deficit, with errors retaining their mixed
orders θ² d and θ³ rather than the much larger uniform θ² error. -/
theorem R41_middle_MGF_mixed {a c θ μ : ℝ}
    (hμ : μ=1+Real.exp (-μ)) (hθ : 0≤θ) (ht : θ≤1/12)
    (ha : |a-μ|≤ |c-μ|) (hc : |c-μ|≤1) :
    let x := |a-μ|
    let d := |c-μ|
    Real.log (actionMGF c θ/actionMGF a θ).toReal ≤
      -(5/18*actionP 3)*θ*d^2+2*θ*x^2+91*θ^2*d+(181/3:ℝ)*θ^3*d+2107*θ^4 := by
  intro x d
  have hm := (R41_optimal_actionP μ hμ).1
  have hm2 : μ≤2 := by
    have H := Real.exp_le_exp.mpr (neg_nonpos.mpr hm.le)
    rw [Real.exp_zero] at H
    linarith only [H,hμ]
  have hm1 : 0≤μ-1 := by linarith [Real.exp_pos (-μ)]
  have hc3 : |c|≤3 := by
    rw [show c=(c-μ)+μ by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hm]; linarith)
  have ha3 : |a|≤3 := by
    rw [show a=(a-μ)+μ by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hm]; linarith)
  have ha1 := ha.trans hc
  have hd0 : 0≤ d := abs_nonneg _
  have hcd : c≤3 := (le_abs_self c).trans hc3
  have hsx : x^2=(a-μ)^2 := sq_abs _
  have hsd : d^2=(c-μ)^2 := sq_abs _
  have hMeanC := R41_actionMean_quadratic_loss hcd hμ hc
  have hMeanA := (abs_le.mp (actionMean_quadratic_remainder hμ ha1)).2
  change μ-actionMean a-actionP μ/2*(a-μ)^2≤(11/9:ℝ)*x^3 at hMeanA
  have hX3 : x^3≤ x^2 := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left ha1 (sq_nonneg x)
  have hMeanA' : μ-actionMean a≤2*x^2 := by
    rw [← hsx] at hMeanA
    have Q := mul_le_mul_of_nonneg_right (actionP_le_one μ) (sq_nonneg x)
    linarith only [hMeanA,hX3,Q,sq_nonneg x]
  have h1 := mul_le_mul_of_nonneg_right
    (show actionMean c-actionMean a≤ -(5/18*actionP 3)*d^2+2*x^2 by rw [hsd]; linarith only [hMeanC,hMeanA']) hθ
  have hv (z : ℝ) (hz : |z-μ|≤d) : |actionVariance z-μ|≤91*d := by
    have hZ : |z-μ|≤1 := hz.trans hc
    have H := actionVariance_linear_remainder hμ hZ
    have h2 : (z-μ)^2≤ |z-μ| := by
      rw [← sq_abs]
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hZ (abs_nonneg (z-μ))
    rw [show actionVariance z-μ=(actionVariance z-μ-(μ-1)*(z-μ))+(μ-1)*(z-μ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hm1]
    have H' := mul_le_mul_of_nonneg_right (show μ-1≤1 by linarith) (abs_nonneg (z-μ))
    linarith only [H,h2,H',hz]
  have h2 := mul_le_mul_of_nonneg_right
    (show actionVariance c-actionVariance a≤182*d by
      linarith only [(abs_le.mp (hv c (le_refl d))).2,(abs_le.mp (hv a ha)).1])
    (show 0≤θ^2/2 by positivity)
  have hta := actionThird_local_lipschitz hμ ha1
  have htc := actionThird_local_lipschitz hμ hc
  have h3 := mul_le_mul_of_nonneg_right
    (show actionThird c-actionThird a≤362*d by
      linarith only [(abs_le.mp htc).2,(abs_le.mp hta).1,ha])
    (show 0≤θ^3/6 by positivity)
  have Ac := (abs_le.mp (R41_realMGF_cubic_uniform c θ hc3 hθ ht)).2
  have Aa := (abs_le.mp (R41_realMGF_cubic_uniform a θ ha3 hθ ht)).1
  rw [R41_actionMGF_log_ratio a c θ (by linarith)]
  unfold logMGFCubicJet at Ac Aa
  nlinarith only [h1,h2,h3,Ac,Aa]

#print axioms R41_actionMean_quadratic_loss
#print axioms R41_middle_MGF_mixed
end StrongMaximalEndpoint
