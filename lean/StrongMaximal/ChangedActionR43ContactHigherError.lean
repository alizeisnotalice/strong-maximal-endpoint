import StrongMaximal.ChangedActionR43ContactRecurrence
import StrongMaximal.ChangedActionR43ContactSlopeError

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- At any fixed tilt, subtract the signed mass before taking absolute
values. A mere absolute bound on the convolution cannot give this gain. -/
theorem R43_signed_left_centered_jet_bound (N j : ℕ) (q B : ℝ) (hq : 0<q)
    (g : ℝ→ℝ) (hg : ContDiff ℝ 4 g) (hj : j<4)
    (hB : 0≤B) (hG : ∀ x, |iteratedDeriv (j+1) g x|≤B) :
    let W := R43_signedLeftWeight N q
    let M := ∫ u : ℝ in Ioi 0,W u
    |(∫ u : ℝ in Ioi 0,W u*iteratedDeriv j g (-u))-iteratedDeriv j g 0*M|
      ≤ B*(1/q^2+2/((N:ℝ)*q^3)) := by
  intro W M
  let G := iteratedDeriv j g
  let F := fun u : ℝ => G (-u)-G 0
  have hc : Continuous G := hg.continuous_iteratedDeriv j (by exact_mod_cast hj.le)
  have hF : Continuous F := (hc.comp continuous_neg).sub continuous_const
  have hDer (x : ℝ) : HasDerivAt G (iteratedDeriv (j+1) g x) x := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  have hp (u : ℝ) (hu : 0<u) : |F u|≤B*u+0*u^2 := by
    have e := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hDer x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hG x)
      (mem_univ (0:ℝ)) (mem_univ (-u))
    simpa only [F,Real.norm_eq_abs,sub_zero,abs_neg,abs_of_pos hu,zero_mul,add_zero] using e
  obtain ⟨hI,h⟩ := R43_signed_quadratic_integral_bound N q B 0 hq hB le_rfl F hF hp
  let ν := (volume:Measure ℝ).restrict (Ioi 0)
  have hW : Integrable W ν := by
    simpa only [W,ν,pow_zero,one_mul,IntegrableOn] using (R43_signed_left_moment_exact N 0 hq).1
  have hC := hW.const_mul (G 0)
  have he (u : ℝ) : W u*F u+G 0*W u=W u*G (-u) := by unfold F; ring
  change Integrable (fun u => W u*F u) ν at hI
  have e := integral_add hI hC
  simp only [he,integral_const_mul] at e
  change (∫ u : ℝ in Ioi 0,W u*G (-u))=(∫ u : ℝ in Ioi 0,W u*F u)+G 0*M at e
  change |(∫ u : ℝ in Ioi 0,W u*G (-u))-G 0*M|≤_
  rw [e,add_sub_cancel_right]
  simpa only [zero_mul,add_zero] using h

/-- Algebra of the second and third derivative errors after the
zeroth-order contribution has been canceled. -/
theorem R43_contact_higher_jet_numeric (d h h₁ h₂ h₃ g₁ g₂ g₃ J₂ J₃ M H E₂ E₃ : ℝ)
    (hd : 0<d) (hMass : |h-M|≤H)
    (hC₂ : |J₂-M*g₂|≤E₂) (hC₃ : |J₃-M*g₃|≤E₃)
    (e₂ : d*h₂=J₂-h*g₂-2*h₁*g₁)
    (e₃ : d*h₃=J₃-h*g₃-3*h₁*g₂-3*h₂*g₁) :
    |h₂|≤(E₂+H* |g₂|+2* |h₁| * |g₁|)/d ∧
    |h₃|≤(E₃+H* |g₃|+3* |h₁| * |g₂|+3* |h₂| * |g₁|)/d := by
  have h₂' : d*h₂=(J₂-M*g₂)-(h-M)*g₂-2*h₁*g₁ := by rw [e₂]; ring
  have h₃' : d*h₃=(J₃-M*g₃)-(h-M)*g₃-3*h₁*g₂-3*h₂*g₁ := by rw [e₃]; ring
  have hM₂ := mul_le_mul_of_nonneg_right hMass (abs_nonneg g₂)
  have hM₃ := mul_le_mul_of_nonneg_right hMass (abs_nonneg g₃)
  have e (c x y : ℝ) (hc : 0≤c) : |c*x*y|=c* |x| * |y| := by
    simp only [abs_mul, abs_of_nonneg hc]
  constructor
  · apply (le_div_iff₀ hd).2
    rw [mul_comm,← abs_of_pos hd,← abs_mul,h₂']
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add hC₂ hM₂)
    · rw [e _ _ _ (by norm_num)]
  · apply (le_div_iff₀ hd).2
    rw [mul_comm,← abs_of_pos hd,← abs_mul,h₃']
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add hC₃ hM₃)
      · rw [e _ _ _ (by norm_num)]
    · rw [e _ _ _ (by norm_num)]

set_option maxHeartbeats 5200000 in
/-- Explicit bounds for the true relative deficit on the physical point. -/
theorem R43_contact_relative_deficit_higher_error (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let r := T*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let d := g 0
    let f := R41_referenceDensity a t
    let h := fun x => R43_trueDeficit a N t (r+x)/f (r+x)
    let M := R43_signedLeftMass N q
    let H := (R43_earlyMillsConst/(T*q^2))*M
    let L := 1/q^2+2/((N:ℝ)*q^3)
    let B₃ := 32*R41_densityConst 3/τ^4
    let B₄ := 32*R41_densityConst 4/τ^5
    |iteratedDeriv 2 h 0|≤(B₃*L+H* |iteratedDeriv 2 g 0|+2* |deriv h 0| * |deriv g 0|)/d ∧
    |iteratedDeriv 3 h 0|≤(B₄*L+H* |iteratedDeriv 3 g 0|+3* |deriv h 0| * |iteratedDeriv 2 g 0|
      +3* |iteratedDeriv 2 h 0| * |deriv g 0|)/d := by
  intro t T τ r g d f h M H L B₃ B₄
  let W := R43_signedLeftWeight N q
  let J := fun j : ℕ => ∫ u : ℝ in Ioi 0,W u*iteratedDeriv j g (-u)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold T t; positivity)
  have hd : 0<d := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/τ).trans_le
    (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hM : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le
    (R43_signedLeftMass_floor hN hq hGate)
  have hIntegral : (∫ u : ℝ in Ioi 0,W u)=M := by
    have e := (R43_signed_left_moment_exact N 0 hq).2
    norm_num [Nat.factorial] at e
    unfold M R43_signedLeftMass W
    rw [e]
  have hRatio : |h 0/M-1|≤R43_earlyMillsConst/(T*q^2) := by
    unfold h
    rw [add_zero,div_div,mul_comm (f r) M]
    exact R43_earlyMills_physical a μ q n N hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
  have hMass : |h 0-M|≤H := by
    have e : (h 0/M-1)*M=h 0-M := by field_simp [hM.ne']
    rw [← e,abs_mul,abs_of_pos hM]
    exact mul_le_mul_of_nonneg_right hRatio hM.le
  obtain ⟨hg,hB⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hB₃ : 0≤B₃ := by unfold B₃ R41_densityConst; positivity [Real.pi_pos]
  have hB₄ : 0≤B₄ := by unfold B₄ R41_densityConst; positivity [Real.pi_pos]
  have hC₂ : |J 2-M*iteratedDeriv 2 g 0|≤B₃*L := by
    rw [mul_comm M,← hIntegral]
    exact R43_signed_left_centered_jet_bound N 2 q B₃ hq g hg (by norm_num) hB₃ (hB 3 (by norm_num))
  have hC₃ : |J 3-M*iteratedDeriv 3 g 0|≤B₄*L := by
    rw [mul_comm M,← hIntegral]
    exact R43_signed_left_centered_jet_bound N 3 q B₄ hq g hg (by norm_num) hB₄ (hB 4 (by norm_num))
  have hRec := (R43_contact_relative_deficit_spatial_recurrence a μ q N n
    hN ha hμ hq hq' hscaled hCut hSkew hErr).2
  change ∀ j≤3, d*iteratedDeriv j h 0=J j-
    ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i h 0*iteratedDeriv (j-i) g 0 at hRec
  have e₂ := hRec 2 (by norm_num)
  have e₃ := hRec 3 (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,iteratedDeriv_one] at e₂ e₃
  exact R43_contact_higher_jet_numeric d (h 0) (deriv h 0) (iteratedDeriv 2 h 0)
    (iteratedDeriv 3 h 0) (deriv g 0) (iteratedDeriv 2 g 0) (iteratedDeriv 3 g 0)
    (J 2) (J 3) M H (B₃*L) (B₄*L) hd hMass hC₂ hC₃
    (by linarith only [e₂]) (by linarith only [e₃])

#print axioms R43_contact_relative_deficit_higher_error
#print axioms R43_signed_left_centered_jet_bound
#print axioms R43_contact_higher_jet_numeric
end StrongMaximalEndpoint
