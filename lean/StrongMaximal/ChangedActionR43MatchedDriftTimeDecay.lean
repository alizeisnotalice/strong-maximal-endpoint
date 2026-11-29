import StrongMaximal.ChangedActionR43CurrentContactScale

namespace StrongMaximalEndpoint

set_option maxHeartbeats 9500000 in
/-- Uniform actual drift estimate for every terminal N≥T². A deliberately
weaker power-rate than the manuscript's logarithmic rate suffices. -/
theorem R43_matched_drift_power_budget (b C N T q w : ℝ)
    (hC : 0 ≤ C) (hN : T^2 ≤ N) (hw : 1 ≤ w) (hwT : w^24=T) (hq : 0<q)
    (hqL : w^12 ≤ T*q) (hb : b^2 ≤ C*Real.log N/N) :
    |b|/q ≤ 2*Real.sqrt C/w^6 := by
  have hw₀ : 0<w := by linarith only [hw]
  have hT : 0<T := by rw [← hwT]; positivity
  have hN₀ : 0<N := (by positivity : 0<T^2).trans_le hN
  have hNl : 0 ≤ Real.log N := by
    have h₁ : 1 ≤ T := by rw [← hwT]; exact one_le_pow₀ hw
    have ht₂ : (1:ℝ) ≤ T^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h₁ 2
    have hn : 1 ≤ N := ht₂.trans hN
    exact Real.log_nonneg hn
  have hlog := Real.log_le_rpow_div hN₀.le (show (0:ℝ)<1/4 by norm_num)
  have hlog' : Real.log N ≤ 4*N^((1:ℝ)/4) := by linarith only [hlog]
  have hwN : w^48 ≤ N := by rw [show w^48=(w^24)^2 by ring,hwT]; exact hN
  have hN₁ : w^36 ≤ N^((3:ℝ)/4) := by
    have H := Real.rpow_le_rpow (show 0 ≤ w^48 by positivity) hwN (by norm_num : (0:ℝ)≤3/4)
    have e : (w^48)^((3:ℝ)/4)=w^36 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hw₀.le]
      norm_num [Real.rpow_natCast]
    rw [e] at H
    exact H
  have hN₂ : w^36*N^((1:ℝ)/4) ≤ N := by
    have H := mul_le_mul_of_nonneg_right hN₁ (show 0 ≤ N^((1:ℝ)/4) by positivity)
    rw [← Real.rpow_add hN₀,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one] at H
    exact H
  have hB : b^2*w^36 ≤ 4*C := by
    have H := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC) hN₀.le)
    have H' := mul_le_mul_of_nonneg_right (hb.trans H) (show 0 ≤ w^36 by positivity)
    have hn := mul_le_mul_of_nonneg_left hN₂ (show 0 ≤ 4*C by positivity)
    have hnn : (C*(4*N^((1:ℝ)/4))/N)*w^36 ≤ 4*C := by
      have e : (C*(4*N^((1:ℝ)/4))/N)*w^36=(4*C*(w^36*N^((1:ℝ)/4)))/N := by ring
      rw [e]
      exact (div_le_iff₀ hN₀).2 hn
    exact H'.trans hnn
  have hqW : 1 ≤ w^12*q := by
    have H := mul_le_mul_of_nonneg_left hqL (show 0 ≤ (w^12)⁻¹ by positivity)
    have e : (w^12)⁻¹*w^12=1 := inv_mul_cancel₀ (pow_pos hw₀ _).ne'
    have e' : (w^12)⁻¹*(T*q)=w^12*q := by
      rw [← hwT]
      field_simp [hw₀.ne'] <;> ring
    rwa [e,e'] at H
  have hqW₂ : 1 ≤ w^24*q^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hqW 2
    rw [one_pow,mul_pow,← pow_mul] at H
    exact H
  have hSQ : (|b| *w^6)^2 ≤ (2*Real.sqrt C*q)^2 := by
    rw [mul_pow,sq_abs,← pow_mul]
    rw [show (6:ℕ)*2=12 by decide]
    have H₁ := mul_le_mul_of_nonneg_left hqW₂ (show 0 ≤ 4*C by positivity)
    have HH : (b^2*w^12)*w^24 ≤ (4*C*q^2)*w^24 := by
      calc
        _ = b^2*w^36 := by ring
        _ ≤ 4*C := hB
        _ ≤ _ := by nlinarith only [H₁]
    have H := le_of_mul_le_mul_right HH (show 0<w^24 by positivity)
    have e : (2*Real.sqrt C*q)^2=4*C*q^2 := by rw [mul_pow,mul_pow,Real.sq_sqrt hC]; ring
    rwa [e]
  have H := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).1 hSQ
  apply (div_le_iff₀ hq).2
  rw [show (2*Real.sqrt C/w^6)*q=(2*Real.sqrt C*q)/w^6 by ring]
  exact (le_div_iff₀ (show 0<w^6 by positivity)).2 H

#print axioms R43_matched_drift_power_budget
end StrongMaximalEndpoint
