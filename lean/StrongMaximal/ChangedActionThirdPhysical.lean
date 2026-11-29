import StrongMaximal.ChangedActionThirdCenter
import StrongMaximal.TiltedDensityDerivativeBounds

namespace StrongMaximalEndpoint

private theorem edgeRef_C3 (κ : ℝ) : ContDiff ℝ 3 (edgeRef κ) := by
  have hf : edgeRef κ = fun x : ℝ => edgeG x - κ/6 * edgeG3 x := by
    funext x
    rfl
  rw [hf]
  simp only [edgeG3,edgeG_closed]
  fun_prop

theorem actualCenteredTiltedDensity_center_third (a θ : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let s := tiltedStandardDeviation a θ n
    |iteratedDeriv 3 (actualCenteredTiltedDensity a θ (p+2)) 0 -
      5*tiltedSkewness a θ n * edgeG 0/(2*s^4)| ≤
        tiltedOrderBudget a θ (p-2) 3/(2*Real.pi*s^4) := by
  let n := p+3
  let s := tiltedStandardDeviation a θ n
  let κ := tiltedSkewness a θ n
  let g := actualCenteredTiltedDensity a θ (p+2)
  let r := fun x : ℝ => s⁻¹*edgeRef κ (x/s)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (show 0 < n by omega) (by linarith)
  have hg : ContDiff ℝ 3 g :=
    (actualCenteredTiltedDensity_higher_bound a θ p 3 (by omega) ha hθ0 hθ).1
  have hr : ContDiff ℝ 3 r := contDiff_const.mul
    ((edgeRef_C3 κ).comp (contDiff_id.div_const s))
  have hR : iteratedDeriv 3 r 0 = 5*κ*edgeG 0/(2*s^4) := by
    have hfun : r = fun x : ℝ => s⁻¹ * edgeRef κ (s⁻¹*x) := by
      funext x
      unfold r
      rw [div_eq_mul_inv,mul_comm x]
    rw [hfun,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul (edgeRef_C3 κ)]
    simp only [mul_zero,edgeRef_third_center]
    field_simp [hs.ne']
    <;> ring
  have hI := (actualCenteredTiltedDensity_higher_error a θ p 3 (by omega) ha hθ0 hθ).2 0
  change |iteratedDeriv 3 (g-r) 0| ≤ _ at hI
  rw [iteratedDeriv_sub hg.contDiffAt hr.contDiffAt,hR] at hI
  have hs' : p+3-(3+2)=p-2 := by omega
  simpa only [g,κ,s,n,hs'] using hI

#print axioms actualCenteredTiltedDensity_center_third
end StrongMaximalEndpoint
