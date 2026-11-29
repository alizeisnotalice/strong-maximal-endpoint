import StrongMaximal.ChangedActionR43SignedConvolutionTower

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 3500000 in
/-- First centered spatial derivative of the physical relative deficit.
The subtraction occurs inside the signed integral, exposing the curvature
times the signed first moment instead of taking absolute moments too early. -/
theorem R43_contact_relative_deficit_first (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let W := R43_signedLeftWeight N q
    let f := R41_referenceDensity a t
    let h := fun x => R43_trueDeficit a N t (r+x)/f (r+x)
    HasDerivAt h
      ((∫ u : ℝ in Ioi 0, W u*(deriv g (-u)-deriv g 0*(g (-u)/g 0)))/g 0) 0 := by
  intro t r g W f h
  let τ := Real.sqrt (t:ℝ)
  let J := fun x => ∫ u : ℝ in Ioi 0,W u*g (x-u)
  let J' := fun x => ∫ u : ℝ in Ioi 0,W u*deriv g (x-u)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold t; positivity)
  have hG := R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr
  have hg : 0<g 0 := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/τ).trans_le hG.2.1
  obtain ⟨hC,hB⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hgC : Continuous g := hC.continuous
  have hgD : Continuous (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hC.continuous_iteratedDeriv 1 (by norm_num)
  have hDj (x : ℝ) : HasDerivAt g (deriv g x) x := (hC.differentiable (by norm_num) x).hasDerivAt
  let B := fun j : ℕ => 32*R41_densityConst j/τ^(j+1)
  have hB₀ (j : ℕ) : 0≤B j := by unfold B R41_densityConst; positivity [Real.pi_pos]
  have hJ : HasDerivAt J (J' 0) 0 := R43_signed_left_convolution_derivative N q 0 (B 0) (B 1) hq
    (hB₀ 0) (hB₀ 1) g (deriv g) hgC hgD hDj
    (fun x => by simpa only [iteratedDeriv_zero] using hB 0 (by norm_num) x)
    (fun x => by simpa only [iteratedDeriv_one] using hB 1 (by norm_num) x)
  have hq₁ : -q<1 := by linarith only [hq]
  let A := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hA : 0<A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hq₁).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hq₁)) (weightExp_ne_top _))
  have he : h =ᶠ[𝓝 0] (fun x => J x/g x) := by
    apply Eventually.of_forall
    intro x
    have e := R43_fixed_left_tilt_displacement a μ q x ha hμ hq hN (k:=n+15) (by omega)
    simp only [show n+15+1=n+16 by omega] at e
    change f (r+x)=A*Real.exp (q*x)*g x ∧
      R43_trueDeficit a N t (r+x)=(A*Real.exp (q*x))*J x at e
    unfold h
    rw [e.1,e.2, mul_div_mul_left _ _ (mul_pos hA (Real.exp_pos _)).ne']
  have R := (hJ.div (hDj 0) hg.ne').congr_of_eventuallyEq he
  change HasDerivAt h ((J' 0*g 0-J 0*deriv g 0)/(g 0)^2) 0 at R
  refine R.congr_deriv ?_
  have hWi : IntegrableOn (fun u => |W u|) (Ioi (0:ℝ)) := by
    simpa only [pow_zero,one_mul,W] using (R43_signedLeft_abs_moment N 0 hq).1
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  have hInt {G : ℝ→ℝ} (hCG : Continuous G) {j : ℕ} (hG' : ∀ x, |G x|≤B j) :
      IntegrableOn (fun u : ℝ => W u*G (-u)) (Ioi (0:ℝ)) := by
    refine (hWi.mul_const (B j)).mono'
      (hW.mul (hCG.comp continuous_neg)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hG' _) (abs_nonneg _)
  have hI := hInt hgC (j:=0) (fun x => by simpa only [iteratedDeriv_zero] using hB 0 (by norm_num) x)
  have hI' := hInt hgD (j:=1) (fun x => by simpa only [iteratedDeriv_one] using hB 1 (by norm_num) x)
  let M := deriv g 0/g 0
  have h₀ : (∫ u : ℝ in Ioi 0,W u*(deriv g (-u)-deriv g 0*(g (-u)/g 0)))=J' 0-M*J 0 := by
    have e (u : ℝ) : W u*(deriv g (-u)-deriv g 0*(g (-u)/g 0))=
      W u*deriv g (-u)-M*(W u*g (-u)) := by unfold M; ring
    simp_rw [e]
    have H : (∫ u : ℝ in Ioi 0,W u*deriv g (-u)-M*(W u*g (-u)))=
      (∫ u : ℝ in Ioi 0,W u*deriv g (-u))-(∫ u : ℝ in Ioi 0,M*(W u*g (-u))) :=
      integral_sub hI' (hI.const_mul M)
    rw [H,integral_const_mul]
    simp only [J',J,zero_sub]
  rw [h₀]
  unfold M
  field_simp [hg.ne'] <;> ring

#print axioms R43_contact_relative_deficit_first
end StrongMaximalEndpoint
