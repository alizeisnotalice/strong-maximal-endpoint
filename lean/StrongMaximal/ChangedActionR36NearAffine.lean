import StrongMaximal.ChangedActionR36ActualFarKernel
import StrongMaximal.ChangedActionR36NearActionClose

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 2300000 in
/-- All actions share a common affine expansion in action mean. The initial
slope is exact and is not shifted to the successor layer in this estimate. -/
theorem R36_actual_kernel_affine_error (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r d B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    deriv v r= -d →
    (∀ x≤r, |deriv (deriv v) x|≤B*Real.exp ((1/8:ℝ)*(r-x))) →
    (∀ x≤r, DifferentiableAt ℝ F x ∧ |deriv F x|≤L*Real.exp ((1/8:ℝ)*(r-x))) →
    ∀ c≥0, |K c-(v r+F r+d*actionMean c)|≤8*R41_doobMomentPolyConst*(B+L) := by
  intro v F V K hD hV hF
  have hv : Continuous v := R36_reference_toReal_continuous a μ ha hμ hN t
  obtain ⟨hFcont,hFzero⟩ := R36_nonlinearCorrection_cont_left a ℓ α μ s ha hμ hN ht
  have hv₁ (x : ℝ) (hx : x≤r) : HasDerivAt v (deriv v x) x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).1.differentiableAt.hasDerivAt
  have hv₂ (x : ℝ) (hx : x≤r) : ∃ d', HasDerivAt (deriv v) d' x ∧
      |d'|≤B*Real.exp ((1/8:ℝ)*(r-x)) :=
    ⟨_,(R36_reference_actual_derivatives a μ ha hμ hN ht x).2.differentiableAt.hasDerivAt,hV x hx⟩
  let G := fun z => v (r-z)-v r-d*z
  have hG (z : ℝ) (hz : 0≤z) : |G z|≤B*z^2*Real.exp ((1/8:ℝ)*z) := by
    have H := R36_weighted_taylor_first (F:=v) (D:=deriv v) (r:=r) (a:=0) (B:=B) (k:=1/8)
      le_rfl hB (by norm_num) hv₁ hv₂ z hz
    rw [sub_zero,hD] at H
    simpa only [G,mul_zero,zero_mul,Real.exp_zero,mul_one,sub_eq_add_neg,neg_mul,neg_zero,add_zero] using H
  let J := fun z => F (r-z)-F r
  have hJ (z : ℝ) (hz : 0≤z) : |J z|≤L*z^1*Real.exp ((1/8:ℝ)*z) := by
    simpa only [J,pow_one] using R36_weighted_first_difference_from_right F hL (by norm_num : (0:ℝ)≤1/8)
      (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2) z hz
  let E := 8*R41_doobMomentPolyConst*(B+L)
  have hPert (u : ℝ) (hu : 0≤u) : |K u-(v r+F r+d*actionMean u)|≤E := by
    have mG : Measurable G := ((hv.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub
      measurable_const).sub (by fun_prop)
    have mJ : Measurable J := (hFcont.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub measurable_const
    have H₁ := R36_increment_poly_envelope_uniform u B (1/8) hu hB le_rfl 2 (by norm_num) G mG hG
    have H₂ := R36_increment_poly_envelope_uniform u L (1/8) hu hL le_rfl 1 (by norm_num) J mJ hJ
    have hi : Integrable (fun z => v (r-z)) (incrementLaw u) := by
      have hAff (x : ℝ) (hx : x<0) : v x=(1+(t:ℝ)*actionMean a/N)+(-(1/(N:ℝ)))*x := by
        unfold v
        rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]
        ring
      exact R36_left_affine_increment_integrable hv _ _ hAff r u hu
    have hFi : Integrable (fun z => F (r-z)) (incrementLaw u) :=
      R36_left_affine_increment_integrable hFcont 0 0 (fun x hx => by
        change F x=0+0*x
        have h : F x=0 := hFzero x hx
        rw [h]; ring) r u hu
    let A := fun z : ℝ => v r+d*z
    have hAi : Integrable A (incrementLaw u) := (R43_integral_affine u _ _).1
    have gEq : (∫ z,G z ∂incrementLaw u)=(∫ z,v (r-z) ∂incrementLaw u)-(v r+d*actionMean u) := by
      have eq : G=(fun z => v (r-z))-A := by funext z; unfold G A; simp only [Pi.sub_apply]; ring
      rw [eq]
      exact (integral_sub hi hAi).trans (congrArg (fun x : ℝ => (∫ z,v (r-z) ∂incrementLaw u)-x)
        (R43_integral_affine u _ _).2)
    have fEq : (∫ z,J z ∂incrementLaw u)=(∫ z,F (r-z) ∂incrementLaw u)-F r := by
      unfold J
      rw [integral_sub hFi (integrable_const _),integral_const]
      simp [Measure.real_def]
    have vEq : (fun z => V (r-z))=(fun z => v (r-z))+(fun z => F (r-z)) := by
      funext z
      unfold V F v R36_nonlinearCorrection
      simp only [Pi.add_apply]
      ring
    have qEq : K u-(v r+F r+d*actionMean u)=
        (∫ z,G z ∂incrementLaw u)+(∫ z,J z ∂incrementLaw u) := by
      unfold K
      rw [vEq,gEq,fEq]
      have intEq : integral (incrementLaw u) ((fun z => v (r-z))+(fun z => F (r-z)))=
        (∫ z,v (r-z) ∂incrementLaw u)+(∫ z,F (r-z) ∂incrementLaw u) := integral_add hi hFi
      rw [intEq]
      ring
    rw [qEq]
    exact (abs_add_le _ _).trans ((add_le_add H₁ H₂).trans_eq (by unfold E; ring))
  exact hPert

set_option maxHeartbeats 2900000 in
/-- Physical near-action residuals follow from the same reachable estimates
as far exclusion, plus the change of exact slope between adjacent layers. -/
theorem R36_near_spatial_from_affine (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r c d₀ d B L : ℝ) (hc : 0≤c) (hc' : c≤3)
    (hB : 0≤B) (hL : 0≤L) :
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    deriv v r= -d₀ →
    (∀ x≤r, |deriv (deriv v) x|≤B*Real.exp ((1/8:ℝ)*(r-x))) →
    (∀ x≤r, DifferentiableAt ℝ F x ∧ |deriv F x|≤L*Real.exp ((1/8:ℝ)*(r-x))) →
    |K c-V (r-c)-(actionMean c-c)*d|≤
      (8*R41_doobMomentPolyConst+9*Real.exp (3/8))*(B+L)+|actionMean c-c| * |d-d₀| ∧
    |deriv V (r-c)+d|≤3*Real.exp (3/8)*(B+L)+|d-d₀| := by
  intro v F V K hd hV hF
  have hv₀ (x : ℝ) : DifferentiableAt ℝ v x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).1.differentiableAt
  have hv₁ (x : ℝ) : DifferentiableAt ℝ (deriv v) x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).2.differentiableAt
  have hv₂ (x : ℝ) (hx : x≤r) : ∃ d', HasDerivAt (deriv v) d' x ∧
      |d'|≤B*Real.exp ((1/8:ℝ)*(r-x)) :=
    ⟨_,(hv₁ x).hasDerivAt,hV x hx⟩
  have h₀ := R36_actual_kernel_affine_error a μ ℓ α s ha hμ hN ht r d₀ B L hB hL hd hV hF c hc
  have h₁ := R36_weighted_taylor_first (F:=v) (D:=deriv v) (r:=r) (a:=0) (B:=B) (k:=1/8)
      le_rfl hB (by norm_num) (fun x _ => (hv₀ x).hasDerivAt) hv₂ c hc
  rw [sub_zero,hd] at h₁
  simp only [mul_zero,zero_mul,Real.exp_zero,mul_one,sub_zero,abs_of_nonneg hc,max_eq_right hc,neg_mul] at h₁
  have h₂ := R36_weighted_first_difference_from_right F hL (show (0:ℝ)≤1/8 by norm_num)
    (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2) c hc
  have h₃ := R36_weighted_first_difference_from_right (deriv v) hB (show (0:ℝ)≤1/8 by norm_num)
    (fun x _ => hv₁ x) hV c hc
  have hRc : r-c≤r := sub_le_self _ hc
  have hF₁ := (hF (r-c) hRc).2
  rw [show r-(r-c)=c by ring] at hF₁
  have hE : Real.exp ((1/8:ℝ)*c)≤Real.exp (3/8) := Real.exp_le_exp.mpr (by linarith only [hc'])
  have hA : (fun x => v x+F x)=V := by
    funext x
    have e : F x=V x-v x := rfl
    rw [e]; ring
  have hAe : V (r-c)=v (r-c)+F (r-c) := congrFun hA.symm _
  have hAd : deriv V (r-c)=deriv v (r-c)+deriv F (r-c) := by
    rw [← hA]
    exact ((hv₀ _).hasDerivAt.add (hF _ hRc).1.hasDerivAt).deriv
  have h₄ : |V (r-c)-(v r+F r+d₀*c)|≤(B*c^2+L*c)*Real.exp ((1/8:ℝ)*c) := by
    have e : V (r-c)-(v r+F r+d₀*c)=(v (r-c)-v r-d₀*c)+(F (r-c)-F r) := by rw [hAe]; ring
    rw [e]
    have h₁' : |v (r-c)-v r-d₀*c|≤B*c^2*Real.exp ((1/8:ℝ)*c) := by
      convert h₁ using 1 <;> ring
    exact (abs_add_le _ _).trans ((add_le_add h₁' h₂).trans_eq (by ring))
  have h₅ : |V (r-c)-(v r+F r+d₀*c)|≤9*Real.exp (3/8)*(B+L) := by
    refine h₄.trans ?_
    have hc₂ := pow_le_pow_left₀ hc hc' (2:ℕ)
    have hb := mul_le_mul_of_nonneg_left hc₂ hB
    have hl := mul_le_mul_of_nonneg_left hc' hL
    have h := add_le_add hb hl
    refine (mul_le_mul h hE (Real.exp_nonneg _) (by positivity)).trans ?_
    have H := mul_nonneg hL (Real.exp_nonneg (3/8))
    nlinarith only [H]
  have h₆ : |deriv V (r-c)+d₀|≤3*Real.exp (3/8)*(B+L) := by
    have e : deriv V (r-c)+d₀=(deriv v (r-c)-deriv v r)+deriv F (r-c) := by rw [hAd,hd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h₃ hF₁).trans ?_)
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hc' hB) hE (Real.exp_nonneg _) (by positivity)
    have hl := mul_le_mul_of_nonneg_left hE hL
    have H := mul_nonneg hL (Real.exp_nonneg (3/8))
    nlinarith only [hb,hl,H]
  constructor
  · have e : K c-V (r-c)-(actionMean c-c)*d=
      (K c-(v r+F r+d₀*actionMean c))-(V (r-c)-(v r+F r+d₀*c))-(actionMean c-c)*(d-d₀) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add ((abs_sub _ _).trans (add_le_add h₀ h₅)) le_rfl).trans_eq (by ring)
  · rw [show deriv V (r-c)+d=(deriv V (r-c)+d₀)+(d-d₀) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₆ le_rfl)

#print axioms R36_actual_kernel_affine_error
#print axioms R36_near_spatial_from_affine
end StrongMaximalEndpoint
