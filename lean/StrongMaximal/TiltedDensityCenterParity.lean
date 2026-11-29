import StrongMaximal.TiltedDensityDerivativeBounds

namespace StrongMaximalEndpoint

theorem edgeRef_first_center (κ : ℝ) :
    HasDerivAt (edgeRef κ) (-κ/2 * edgeG 0) 0 := by
  have hPoly : HasDerivAt (fun x : ℝ => 3*x-x^3) 3 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).const_mul 3).sub ((hasDerivAt_id (0:ℝ)).pow 3)
    convert h using 1
    · funext y; rfl
    · norm_num
  have h3 : HasDerivAt edgeG3 (3*edgeG 0) 0 := by
    have h := hPoly.mul (edgeG_hasDerivAt 0)
    convert h using 1
    · funext y; rfl
    · simp [edgeG1]
  have h0 : HasDerivAt edgeG 0 0 := by
    simpa [edgeG1] using edgeG_hasDerivAt 0
  unfold edgeRef
  convert h0.sub (h3.const_mul (κ/6)) using 1 <;> ring

/-- Exact cancellation of the Gaussian first derivative at the origin.
The retained odd Edgeworth component gives the nonzero cubic-cumulant term. -/
theorem actualCenteredTiltedDensity_center_first (a θ : ℝ) (p : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let s := tiltedStandardDeviation a θ n
    |deriv (actualCenteredTiltedDensity a θ (p+2)) 0 +
      tiltedSkewness a θ n * edgeG 0/(2*s^2)| ≤
        tiltedOrderBudget a θ p 1/(2*Real.pi*s^2) := by
  let n := p+3
  let s := tiltedStandardDeviation a θ n
  let κ := tiltedSkewness a θ n
  let g := actualCenteredTiltedDensity a θ (p+2)
  let r := fun x : ℝ => s⁻¹*edgeRef κ (x/s)
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (show 0 < n by omega) hθ1
  have dG : DifferentiableAt ℝ g 0 := by
    have H := (actualCenteredTiltedDensity_higher_bound a θ p 1 (by omega) ha hθ0 hθ).1
    exact (H.differentiable (by norm_num)) _
  have dR : HasDerivAt r (-(κ*edgeG 0/(2*s^2))) 0 := by
    have h0 : HasDerivAt (fun x : ℝ => x/s) s⁻¹ 0 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (0:ℝ)).mul_const s⁻¹
    have he : HasDerivAt (edgeRef κ) (-κ/2*edgeG 0) ((fun x : ℝ => x/s) 0) := by
      simpa only [zero_div] using edgeRef_first_center κ
    have hr := (he.comp (0:ℝ) h0).const_mul s⁻¹
    change HasDerivAt (fun x : ℝ => s⁻¹*edgeRef κ (x/s)) _ 0 at hr
    refine hr.congr_deriv ?_
    field_simp [hs.ne']
  have he := (actualCenteredTiltedDensity_higher_error a θ p 1 (by omega) ha hθ0 hθ).2 0
  change |iteratedDeriv 1 (fun x => g x-r x) 0| ≤ _ at he
  rw [iteratedDeriv_one] at he
  change |deriv (g-r) 0| ≤ _ at he
  rw [deriv_sub dG dR.differentiableAt,dR.deriv,sub_neg_eq_add] at he
  have hp : p+3-(1+2)=p := by omega
  simpa only [g,κ,s,n,hp] using he

#print axioms edgeRef_first_center
#print axioms actualCenteredTiltedDensity_center_first
end StrongMaximalEndpoint
