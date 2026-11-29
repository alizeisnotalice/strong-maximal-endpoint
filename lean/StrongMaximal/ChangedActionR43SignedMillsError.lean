import StrongMaximal.ChangedActionSignedTiltRescale

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff

theorem R43_signed_mills_quadratic_error (N : ℕ) {tilt : ℝ} (hθ : 0<tilt)
    (g : ℝ→ℝ) (hg : ContDiff ℝ 2 g) {D E : ℝ}
    (hD : |deriv g 0|≤D) (hE : 0≤E) (h₂ : ∀ x, |iteratedDeriv 2 g x|≤E) :
    |(∫ u : ℝ in Ioi 0,R43_signedLeftWeight N tilt u*g (-u))-
      R43_signedLeftMass N tilt*g 0| ≤
      D*(1/tilt^2+2/((N:ℝ)*tilt^3))+(E/2)*(2/tilt^3+6/((N:ℝ)*tilt^4)) := by
  let W := R43_signedLeftWeight N tilt
  let A := fun u : ℝ => |W u| *(D*u+(E/2)*u^2)
  let F := fun u : ℝ => W u*(g (-u)-g 0)
  have hD0 : 0≤D := (abs_nonneg _).trans hD
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  obtain ⟨h₀,_⟩ := R43_signedLeft_abs_moment N 0 hθ
  obtain ⟨h₁,h₁'⟩ := R43_signedLeft_abs_moment N 1 hθ
  obtain ⟨h₂I,h₂'⟩ := R43_signedLeft_abs_moment N 2 hθ
  have hAI : IntegrableOn A (Ioi 0) := by
    have H := (h₁.const_mul D).add (h₂I.const_mul (E/2))
    refine H.congr (Eventually.of_forall fun u => ?_)
    change D*(u^1* |W u|)+(E/2)*(u^2* |W u|)=A u
    unfold A
    ring
  have hWint : IntegrableOn W (Ioi 0) := by
    have hAbs : IntegrableOn (fun u => |W u|) (Ioi 0) := by simpa only [W,pow_zero,one_mul] using h₀
    refine hAbs.mono' hW.measurable.aestronglyMeasurable (Eventually.of_forall fun u => by rw [Real.norm_eq_abs])
  have hF (u : ℝ) (hu : 0<u) : |F u|≤A u := by
    unfold F A
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have H := R41_quadratic_center_control hg E h₂ (-u)
    rw [abs_neg,abs_of_pos hu] at H
    exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hD hu.le])
  have hFI : IntegrableOn F (Ioi 0) := by
    refine hAI.mono' (hW.mul ((hg.continuous.comp continuous_neg).sub continuous_const)).measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hF u hu
  have hWg : IntegrableOn (fun u => W u*g (-u)) (Ioi 0) := by
    have H := hFI.add (hWint.mul_const (g 0))
    exact H.congr (Eventually.of_forall fun u => by change W u*(g (-u)-g 0)+W u*g 0=W u*g (-u); ring)
  have hInt : (∫ u in Ioi 0,F u)=(∫ u in Ioi 0,W u*g (-u))-R43_signedLeftMass N tilt*g 0 := by
    have hF' : F=(fun u => W u*g (-u))-(fun u => W u*g 0) := by funext u; unfold F; simp only [Pi.sub_apply]; ring
    rw [hF']
    change (∫ u in Ioi 0,W u*g (-u)-W u*g 0)=_
    rw [integral_sub hWg (hWint.mul_const _),integral_mul_const]
    rfl
  rw [← hInt,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hFI.norm hAI (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs]; exact hF u hu)).trans ?_)
  have hEq : (∫ u in Ioi 0,A u)=
      D*(∫ u in Ioi 0,u^1* |W u|)+(E/2)*(∫ u in Ioi 0,u^2* |W u|) := by
    have h : A=(fun u => D*(u^1* |W u|))+(fun u => (E/2)*(u^2* |W u|)) := by
      funext u
      unfold A
      simp only [Pi.add_apply]
      ring
    rw [h]
    have ie := integral_add (h₁.const_mul D) (h₂I.const_mul (E/2))
    change (∫ u in Ioi 0, (fun u => D*(u^1* |W u|)) u+(fun u => (E/2)*(u^2* |W u|)) u)=_ at ie
    rw [integral_const_mul,integral_const_mul] at ie
    exact ie
  rw [hEq]
  have H₁ := mul_le_mul_of_nonneg_left h₁' hD0
  have H₂ := mul_le_mul_of_nonneg_left h₂' (show 0≤E/2 by positivity)
  norm_num [Nat.factorial] at H₁ H₂
  simpa only [W,pow_one,one_div] using add_le_add H₁ H₂

#print axioms R43_signed_mills_quadratic_error
end StrongMaximalEndpoint
