import StrongMaximal.ChangedActionR43EarlyMillsPhysical

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff

private theorem leftLaplacePowExp_integrable (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun z : ℝ => z^k*Real.exp (-r*z)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=(k:ℝ)) (p:=1) (b:=r) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hr
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

private theorem leftLaplacePowExp_integral (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-r*z)) = (k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=r) (by positivity) hr
  rw [show (k:ℝ)+1-1 = (k:ℝ) by ring] at h
  simp only [Real.rpow_natCast] at h
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast,
    Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  simp_rw [neg_mul] 
  rw [h,div_pow,one_pow,one_div,div_eq_mul_inv]
  exact mul_comm _ _

theorem R43_laplace_quadratic_error {tilt : ℝ} (hθ : 0<tilt)
    (g : ℝ→ℝ) (hg : ContDiff ℝ 2 g) {D E : ℝ}
    (hD : |deriv g 0|≤D) (hE : 0≤E) (h₂ : ∀ x, |iteratedDeriv 2 g x|≤E) :
    |(∫ u : ℝ in Ioi 0,(fun u => Real.exp (-tilt*u)) u*g (-u))-
      (1/tilt)*g 0| ≤
      D*(1/tilt^2)+(E/2)*(2/tilt^3) := by
  let W := (fun u => Real.exp (-tilt*u))
  let A := fun u : ℝ => |W u| *(D*u+(E/2)*u^2)
  let F := fun u : ℝ => W u*(g (-u)-g 0)
  have hD0 : 0≤D := (abs_nonneg _).trans hD
  have hW : Continuous W := by unfold W; fun_prop
  have h0 : IntegrableOn W (Ioi 0) := by simpa only [W,pow_zero,one_mul] using leftLaplacePowExp_integrable tilt hθ 0
  have h₁ : IntegrableOn (fun u => u^1* |W u|) (Ioi 0) := by
    simpa only [W,abs_of_nonneg (Real.exp_nonneg _)] using leftLaplacePowExp_integrable tilt hθ 1
  have h₂I : IntegrableOn (fun u => u^2* |W u|) (Ioi 0) := by
    simpa only [W,abs_of_nonneg (Real.exp_nonneg _)] using leftLaplacePowExp_integrable tilt hθ 2
  have h₁' : (∫ u : ℝ in Ioi 0,u^1* |W u|) = 1/tilt^2 := by
    simpa only [W,abs_of_nonneg (Real.exp_nonneg _),Nat.factorial_one,Nat.cast_one]
      using leftLaplacePowExp_integral tilt hθ 1
  have h₂' : (∫ u : ℝ in Ioi 0,u^2* |W u|) = 2/tilt^3 := by
    simpa only [W,abs_of_nonneg (Real.exp_nonneg _),show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat]
      using leftLaplacePowExp_integral tilt hθ 2
  have hAI : IntegrableOn A (Ioi 0) := by
    have H := (h₁.const_mul D).add (h₂I.const_mul (E/2))
    refine H.congr (Eventually.of_forall fun u => ?_)
    change D*(u^1* |W u|)+(E/2)*(u^2* |W u|)=A u
    unfold A
    ring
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
    have H := hFI.add (h0.mul_const (g 0))
    exact H.congr (Eventually.of_forall fun u => by change W u*(g (-u)-g 0)+W u*g 0=W u*g (-u); ring)
  have hInt : (∫ u in Ioi 0,F u)=(∫ u in Ioi 0,W u*g (-u))-(1/tilt)*g 0 := by
    have hF' : F=(fun u => W u*g (-u))-(fun u => W u*g 0) := by funext u; unfold F; simp only [Pi.sub_apply]; ring
    rw [hF']
    change (∫ u in Ioi 0,W u*g (-u)-W u*g 0)=_
    rw [integral_sub hWg (h0.mul_const _),integral_mul_const]
    have hh := leftLaplacePowExp_integral tilt hθ 0
    simp only [pow_zero,one_mul,zero_add,pow_one,Nat.factorial_zero,Nat.cast_one] at hh
    rw [hh]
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
  rw [hEq,h₁',h₂']

#print axioms R43_laplace_quadratic_error
end StrongMaximalEndpoint
