import StrongMaximal.ChangedActionR43ActualPhaseRates

namespace StrongMaximalEndpoint

private theorem R43_ratio_from_power_scale (x a A b c : ℝ) (k : ℕ)
    (hx : 1≤x) (hA : 0≤ A) (hc : 0<c) (hk : 2≤k)
    (ha : a≤ A*x) (hb : c*x^k≤ b) :
    a/b≤A/(c*x) := by
  have hx₀ : 0<x := by linarith only [hx]
  have hcx : 0<c*x^2 := by positivity
  have hxb := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hk) hc.le
  have hD := hxb.trans hb
  have hb₀ : 0<b := hcx.trans_le hD
  calc
    _ ≤ A*x/b := div_le_div_of_nonneg_right ha hb₀.le
    _ ≤ A*x/(c*x^2) := div_le_div_of_nonneg_left (by positivity) hcx hD
    _ = _ := by field_simp [hc.ne',hx₀.ne'] <;> ring

/-- One coarse O(x⁻¹) majorant controls all four phase budgets once the
cube-root contact scale implies W≥l x² and Z≥l x⁴. A twelfth-root time
coordinate suffices because log T≤12x there. -/
theorem R43_phase_decay_budgets_numeric (x L W Z C S l : ℝ)
    (hx : 1≤x) (hL : 0≤ L) (hL' : L≤12*x)
    (hC : 0≤C) (hS : 0≤ S) (hl : 0<l)
    (hW : l*x^2≤ W) (hZ : l*x^4≤ Z) :
    16*(C*L+S)/Z≤ (16*(12*C+S)/l)/x ∧
    4*C*L/W≤ (48*C/l)/x ∧
    8/Z+4*C*L/W^2≤ (8/l+48*C/l^2)/x ∧
    4*C*L/W^3≤ (48*C/l^3)/x := by
  have hx₀ : 0<x := by linarith only [hx]
  have hW₀ : 0≤ W := (by positivity : 0≤l*x^2).trans hW
  have hZ₁ := mul_le_mul_of_nonneg_left hL' hC
  have hV : 16*(C*L+S)≤16*(12*C+S)*x := by
    have h := mul_le_mul_of_nonneg_right hx hS
    nlinarith only [h,hZ₁]
  have hM : 4*C*L≤48*C*x := by nlinarith only [hZ₁]
  have hW₂ : l^2*x^4≤ W^2 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤l*x^2) hW 2
    exact (le_of_eq (show l^2*x^4=(l*x^2)^2 by ring)).trans H
  have hW₃ : l^3*x^6≤ W^3 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤l*x^2) hW 3
    exact (le_of_eq (show l^3*x^6=(l*x^2)^3 by ring)).trans H
  have h0 := R43_ratio_from_power_scale x _ _ Z l 4 hx (by positivity) hl (by decide) hV hZ
  have h1 := R43_ratio_from_power_scale x _ _ W l 2 hx (by positivity) hl (by decide) hM hW
  have h2 := R43_ratio_from_power_scale x 8 8 Z l 4 hx (by norm_num) hl (by decide) (by linarith only [hx]) hZ
  have h3 := R43_ratio_from_power_scale x _ _ (W^2) (l^2) 4 hx (by positivity) (by positivity)
    (by decide) hM hW₂
  have h4 := R43_ratio_from_power_scale x _ _ (W^3) (l^3) 6 hx (by positivity) (by positivity)
    (by decide) hM hW₃
  refine ⟨by simpa only [div_div] using h0,by simpa only [div_div] using h1,?_,by simpa only [div_div] using h4⟩
  rw [add_div]
  simpa only [div_div] using add_le_add h2 h3

/-- Recoordinate the two-sided contact scale without rounding the
dimension or time. With x=T^(1/12), all powers in the error bounds
can be handled as ordinary natural powers of x. -/
theorem R43_contact_twelfth_root_scale (n : ℕ) (q l U : ℝ)
    (hn : 0<n) (hq : 0<q) (hl : 0<l)
    (hLower : l^3≤((n+16:ℕ):ℝ)*q^3)
    (hUpper : ((n+16:ℕ):ℝ)*q^3≤U^3) (hU : 0≤ U) :
    let T := ((n+16:ℕ):ℝ)
    let x := T^((1:ℝ)/12)
    let τ := Real.sqrt (n:ℝ)
    1≤x ∧ 0≤Real.log T ∧ Real.log T≤12*x ∧
    l≤x^4*q ∧ x^4*q≤U ∧ (l/5)*x^2≤τ*q ∧ l^2*x^4≤T*q^2 := by
  intro T x τ
  have hT : 1≤ T := by unfold T; exact_mod_cast (show 1≤n+16 by omega)
  have hT₀ : 0≤ T := by linarith only [hT]
  have hx : 1≤x := Real.one_le_rpow hT (by norm_num)
  have hx₀ : 0<x := by linarith only [hx]
  have he : x^12=T := by
    unfold x
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀,show (1:ℝ)/12*(12:ℕ)=1 by norm_num,Real.rpow_one]
  have hL : Real.log T≤12*x := by
    have H := Real.log_le_rpow_div hT₀ (show (0:ℝ)<1/12 by norm_num)
    change Real.log T≤x/(1/12) at H
    linarith only [H]
  have hEq : (x^4*q)^3=T*q^3 := by rw [mul_pow,← pow_mul]; norm_num only; rw [he]
  have hq₀ : l≤x^4*q := (pow_le_pow_iff_left₀ hl.le (by positivity) (by decide : (3:ℕ)≠0)).1
    (hEq ▸ hLower)
  have hq₁ : x^4*q≤U := (pow_le_pow_iff_left₀ (by positivity) hU (by decide : (3:ℕ)≠0)).1
    (hEq.symm ▸ hUpper)
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn
  have hτ₂ : τ^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have hm : x^6≤5*τ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).1
    rw [← pow_mul,mul_pow,hτ₂]
    norm_num only at *
    rw [he]
    unfold T
    push_cast
    nlinarith only [hn₁]
  have hW : (l/5)*x^2≤τ*q := by
    have H' := mul_le_mul_of_nonneg_right hm hq.le
    have H'' := mul_le_mul_of_nonneg_left hq₀ (show 0≤x^2 by positivity)
    have E : x^2*(x^4*q)=x^6*q := by ring
    rw [E] at H''
    nlinarith only [H',H'']
  have hZ : l^2*x^4≤T*q^2 := by
    rw [← he]
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hq₀ 2) (show 0≤x^4 by positivity)
    exact H.trans_eq (by ring)
  exact ⟨hx,Real.log_nonneg hT,hL,hq₀,hq₁,hW,hZ⟩

/-- The harmonic/source term is small before localization: only the
upper cube-root scale is assumed here, so there is no circularity. -/
theorem R43_precontact_harmonic_decay (x T q P C S b U : ℝ)
    (hx : 1≤x) (hL : Real.log T≤12*x)
    (hq : 0≤q) (hP : 0≤ P) (hC : 0≤C) (hS : 0≤ S)
    (hU : 0≤ U) (hb : b≤ S) (hQ : x^4*q≤ U) :
    q*(P*C*Real.log T+b)≤U*(12*P*C+S)/x := by
  have hx₀ : 0<x := by linarith only [hx]
  have hP₀ : 0≤ P*C := by positivity
  have h := mul_le_mul_of_nonneg_left hL hP₀
  have hB := mul_le_mul_of_nonneg_right hx hS
  have h1 : P*C*Real.log T+b≤(12*P*C+S)*x := by nlinarith only [h,hB,hb]
  have h2 : q*x^2≤ U := by
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by decide : (2:ℕ)≤4)) hq
    rw [mul_comm q]
    exact H.trans hQ
  apply (le_div_iff₀ hx₀).2
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hq) hx₀.le
  have H' := mul_le_mul_of_nonneg_right h2 (show 0≤12*P*C+S by positivity)
  nlinarith only [H,H']

#print axioms R43_precontact_harmonic_decay
#print axioms R43_contact_twelfth_root_scale
#print axioms R43_phase_decay_budgets_numeric
end StrongMaximalEndpoint
