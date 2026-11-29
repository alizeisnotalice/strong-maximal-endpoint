import StrongMaximal.ChangedActionR43BumpTail
import StrongMaximal.ChangedActionLeftMGF

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R43_actionLogMGF_neg_centered (a q : ℝ) (ha : 0≤a) (ha3 : a≤3) (hq : 0≤q) :
    actionLogMGF a (-q)≤ -q*actionMean a+6*q^2 := by
  have h := R41_increment_center_left_mgf a q ha ha3 hq
  have hz : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  have e (z : ℝ) : -q*(z-saddleMean a 0)=q*actionMean a+(-q)*z := by rw [hz]; ring
  simp_rw [e,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos (q*actionMean a)).le] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  change ENNReal.ofReal (Real.exp (q*actionMean a))*actionMGF a (-q)≤_ at h
  have T := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at T
  have hr := ENNReal.toReal_pos (actionMGF_pos a (-q) (by linarith)).ne' (actionMGF_ne_top a (-q) (by linarith))
  rw [← Real.exp_log hr,← Real.exp_add,Real.exp_le_exp] at T
  change q*actionMean a+actionLogMGF a (-q)≤_ at T
  linarith only [T]

theorem R43_leftProbability_gauss (a : ℝ) (ha : 0≤a) (ha3 : a≤3) {t : ℕ}
    (ht : 0<t) (r : ℝ) (hr : r≤(t:ℝ)*actionMean a) :
    R43_leftProbability a t r≤Real.exp (-(((t:ℝ)*actionMean a-r)^2/(24*(t:ℝ)))) := by
  let T := (t:ℝ)
  let x := T*actionMean a-r
  let q := x/(12*T)
  have hT : 0<T := by unfold T; exact_mod_cast ht
  have hx : 0≤x := sub_nonneg.mpr hr
  have hq : 0≤q := by unfold q; positivity
  refine (R43_leftProbability_chernoff a q hq t r).trans (Real.exp_le_exp.mpr ?_)
  have hM := mul_le_mul_of_nonneg_left (R43_actionLogMGF_neg_centered a q ha ha3 hq) hT.le
  calc
    _ ≤ q*r+T*(-q*actionMean a+6*q^2) := add_le_add (le_refl (q*r)) hM
    _ = _ := by unfold q; field_simp [hT.ne']; dsimp [x]; ring

theorem R43_gammaBump_exponential (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (h4 : 4≤t) (ht : t≤N) (r : ℝ) (hr : r≤μ*(t:ℝ)) :
    R43_gammaBump N t r≤(3/2:ℝ)*Real.exp (-(t:ℝ)/384) := by
  have hμ1 : 1≤μ := by linarith [Real.exp_pos (-μ)]
  have hμ2 : μ≤3/2 := by
    have H := Real.exp_le_exp.mpr (show -μ≤ -(1:ℝ) by linarith)
    have hE : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hEm : Real.exp (-1)≤1/2 := by rw [Real.exp_neg,one_div]; exact inv_anti₀ (by norm_num) hE
    linarith only [hμ,H,hEm]
  have hT : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hTT : (t:ℝ)≤N := by exact_mod_cast ht
  have h4' : (4:ℝ)≤t := by exact_mod_cast h4
  have hr' : r≤(3/2:ℝ)*t := hr.trans (mul_le_mul_of_nonneg_right hμ2 hT.le)
  let x := r-(N:ℝ)+1
  have hx : x≤(3/4:ℝ)*t := by unfold x; linarith only [hr',hTT,h4']
  have hm : actionMean 0=1 := by simp [actionMean]
  have hx' : x≤(t:ℝ)*actionMean 0 := by rw [hm,mul_one]; linarith only [hx,hT]
  have H := R43_leftProbability_gauss 0 le_rfl (by norm_num) (show 0<t by omega) x hx'
  rw [hm,mul_one] at H
  have hh : (t:ℝ)/4≤(t:ℝ)-x := by linarith only [hx]
  have hsq := pow_le_pow_left₀ (show 0≤(t:ℝ)/4 by positivity) hh 2
  have hExpo : -(((t:ℝ)-x)^2/(24*(t:ℝ)))≤ -(t:ℝ)/384 := by
    have H := div_le_div_of_nonneg_right hsq (show 0≤24*(t:ℝ) by positivity)
    have he : ((t:ℝ)/4)^2/(24*(t:ℝ))=(t:ℝ)/384 := by field_simp; ring
    rw [he] at H
    linarith only [H]
  have hrN : max 0 r/(N:ℝ)≤ (3/2:ℝ) := by
    apply (div_le_iff₀ hN).mpr
    apply max_le (by positivity)
    exact hr'.trans (mul_le_mul_of_nonneg_left hTT (by norm_num))
  exact (R43_gammaBump_leftProbability N t r).trans
    (mul_le_mul hrN (H.trans (Real.exp_le_exp.mpr hExpo))
      ((R43_leftProbability_data 0 t).2 x).1 (by norm_num))

#print axioms R43_actionLogMGF_neg_centered
#print axioms R43_leftProbability_gauss
#print axioms R43_gammaBump_exponential
end StrongMaximalEndpoint
