import StrongMaximal.ChangedActionPoissonAuxBudget
import StrongMaximal.ChangedActionSaddleJet

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R41_exp_neg_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  let F := fun x : ℝ => 1-x+x^2/2-Real.exp (-x)
  have hD (x : ℝ) : HasDerivAt F (-1+x+Real.exp (-x)) x := by
    have h := (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((hasDerivAt_id x).neg.exp)
    convert h using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq]; ring
  have hF : Continuous F := by unfold F; fun_prop
  have ht := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hF.continuousOn
    (fun x _ => (hD x).differentiableAt.differentiableWithinAt) (fun y _ => by
      rw [(hD y).deriv]
      linarith only [Real.add_one_le_exp (-y)])
  have H := ht (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp [F] at H
  norm_num at H
  linarith

theorem R41_increment_center_left_mgf (a q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 3) (hq : 0 ≤ q) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-q*(z-saddleMean a 0))) ∂incrementLaw a) ≤
      ENNReal.ofReal (Real.exp (6*q^2)) := by
  let p := actionP a
  let m := saddleMean a 0
  have e : m=1+a*p := by simp [m,p,saddleMean,tiltedActionP,actionP]
  have hp : 0 ≤ p := (actionP_pos a).le
  have hp1 : p ≤ 1 := by
    unfold p actionP
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])
  have hq1 : 0 < 1+q := by linarith
  have hG : (1+q)⁻¹ ≤ Real.exp (-q+q^2) := by
    calc
      _ ≤ 1-q+q^2 := by
        apply (inv_le_iff_one_le_mul₀ hq1).2
        nlinarith only [pow_nonneg hq 3]
      _ ≤ _ := by linarith only [Real.add_one_le_exp (-q+q^2)]
  have hBern0 : 0 ≤ 1-p+p*Real.exp (-q*a) :=
    add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp (Real.exp_pos _).le)
  have hBern : 1-p+p*Real.exp (-q*a) ≤ Real.exp (-p*(q*a)+p*(q*a)^2/2) := by
    have H := mul_le_mul_of_nonneg_left (R41_exp_neg_quadratic (mul_nonneg hq ha0)) hp
    have K := Real.add_one_le_exp (-p*(q*a)+p*(q*a)^2/2)
    simpa only [neg_mul] using (show 1-p+p*Real.exp (-(q*a)) ≤
      Real.exp (-p*(q*a)+p*(q*a)^2/2) by nlinarith only [H,K])
  have ht : -q<1 := by linarith
  have he (z : ℝ) : -q*(z-m) = q*m+(-q)*z := by ring
  change (∫⁻ z, ENNReal.ofReal (Real.exp (-q*(z-m))) ∂incrementLaw a) ≤ _
  simp_rw [he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos (q*m)).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, incrementLaw_mgf a ht,
    ← ENNReal.ofReal_mul (Real.exp_pos (q*m)).le]
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (q*m)*((1-(-q))⁻¹*(1-p+p*Real.exp (-q*a))) ≤ _
  rw [sub_neg_eq_add]
  have hA : a^2 ≤ 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 3+a by linarith)]
  have hP : p*a^2 ≤ 9 := by
    have H := mul_le_mul_of_nonneg_right hp1 (sq_nonneg a)
    linarith
  have hQ := mul_le_mul_of_nonneg_right hP (sq_nonneg q)
  calc
    _ ≤ Real.exp (q*m)*(Real.exp (-q+q^2)*Real.exp (-p*(q*a)+p*(q*a)^2/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hG hBern hBern0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [e]
      nlinarith only [hQ,sq_nonneg q]

#print axioms R41_increment_center_left_mgf
end StrongMaximalEndpoint
