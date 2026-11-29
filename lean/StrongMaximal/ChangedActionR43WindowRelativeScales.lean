import StrongMaximal.ChangedActionR43PhysicalWindowJets
import StrongMaximal.ChangedActionR43ShortStepSaddle
import StrongMaximal.ChangedActionR43ContactSaddlePhase

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6100000 in
/-- The physical short-window likelihood and centered-density errors
share a vanishing seventh-root-denominator power in w = T^(1/24). -/
theorem R43_window_density_budget_numeric (T w q x C K U : ℝ)
    (hw : 1 ≤ w) (hT : w^24=T) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hx : |x| ≤ K*w) (hI : w^8*q ≤ U) :
    q*(|x|+10) ≤ U*(K+10)/w^7 ∧
    C/T*(|x|+11+(x^2+10)/2)+q*(|x|+10) ≤
      (C*(K+11+(K^2+10)/2)+U*(K+10))/w^7 := by
  have hw0 : 0<w := by linarith only [hw]
  have ht : 0<T := by rw [← hT]; positivity
  have hX : |x|+10 ≤ (K+10)*w := by
    have H := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤10)
    linarith only [hx,H]
  have hQ : q ≤ U/w^8 := (le_div_iff₀ (show 0<w^8 by positivity)).2 (by rw [mul_comm]; exact hI)
  have hW : q*(|x|+10) ≤ U*(K+10)/w^7 := by
    refine (mul_le_mul hQ hX (by positivity) (by positivity)).trans_eq ?_
    field_simp [hw0.ne'] <;> ring
  have hW₂ : 1 ≤ w^2 := by simpa only [pow_zero] using (pow_le_pow_right₀ hw (by decide : (0:ℕ)≤2))
  have hW₁ : w ≤ w^2 := by simpa only [pow_one] using (pow_le_pow_right₀ hw (by decide : (1:ℕ)≤2))
  have hX₀ : |x|+11 ≤ (K+11)*w^2 := by
    have H := mul_le_mul_of_nonneg_right hW₁ hK
    have H' := mul_le_mul_of_nonneg_left hW₂ (by norm_num : (0:ℝ) ≤ 11)
    nlinarith only [H,H',hx]
  have hX₂ : x^2+10 ≤ (K^2+10)*w^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,mul_pow] at h
    have H := mul_le_mul_of_nonneg_left hW₂ (by norm_num : (0:ℝ)≤10)
    nlinarith only [h,H]
  let A := K+11+(K^2+10)/2
  have hA : 0 ≤ A := by unfold A; positivity
  have hAtom : |x|+11+(x^2+10)/2 ≤ A*w^2 := by unfold A; nlinarith only [hX₀,hX₂]
  have hV : C/T*(|x|+11+(x^2+10)/2) ≤ C*A/w^7 := by
    calc
      _ ≤ C/T*(A*w^2) := mul_le_mul_of_nonneg_left hAtom (by positivity)
      _ = C*A/w^22 := by rw [← hT]; field_simp [hw0.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hw (by decide))
  exact ⟨hW,(add_le_add hV hW).trans_eq (by unfold A; ring)⟩

theorem R43_window_relative_tilt_numeric (T w q q' x K : ℝ)
    (hw : 1 ≤ w) (hwT : w^24=T) (hq : 0<q) (hK : 0 ≤ K) (hx : |x| ≤ K*w)
    (hLower : w^12 ≤ T*q) (hShift : |q'-q| ≤ 2* |x| /T) :
    |q'/q-1| ≤ 2*K/w^11 := by
  have hw₀ : 0<w := by linarith only [hw]
  have ht : 0<T := by rw [← hwT]; positivity
  have e : q'/q-1=(q'-q)/q := by rw [sub_div,div_self hq.ne']
  rw [e,abs_div,abs_of_pos hq]
  refine (div_le_div_of_nonneg_right hShift hq.le).trans ?_
  rw [div_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(K*w)) (by positivity : 0<w^12) hLower).trans_eq
    (by field_simp [hw₀.ne'] <;> ring)

theorem R43_window_relative_variance (a q q' : ℝ) (ha : |a| ≤ 3)
    (hq : 0 ≤ q) (hq' : q ≤ 1/12) (hp : 0 ≤ q') (hp' : q' ≤ 1/12)
    (hClose : q' ≤ (3/2)*q) :
    |tiltedVariance a (-q')/tiltedVariance a (-q)-1| ≤ 215*q := by
  let v := tiltedVariance a (-q)
  let u := tiltedVariance a (-q')
  have hv : 1/2 ≤ v := R36_signed_saddle_variance_half a (-q) (by simpa only [abs_neg,abs_of_nonneg hq] using hq')
  have hv₀ : 0<v := by linarith only [hv]
  have e : u/v-1=(u-v)/v := by rw [sub_div,div_self hv₀.ne']
  change |u/v-1| ≤ _
  rw [e,abs_div,abs_of_pos hv₀]
  have h₁ : |u-tiltedVariance a 0| ≤ 43*q' := R43_negative_saddle_variance_lipschitz a q' ha hp hp'
  have h₂ : |v-tiltedVariance a 0| ≤ 43*q := R43_negative_saddle_variance_lipschitz a q ha hq hq'
  have hUV : |u-v| ≤ 43*(q'+q) := by
    have H := (abs_sub (u-tiltedVariance a 0) (v-tiltedVariance a 0)).trans (add_le_add h₁ h₂)
    simpa only [sub_sub_sub_cancel_right,mul_add] using H
  have hUV' : |u-v| ≤ (215/2)*q := by linarith only [hUV,hClose]
  exact (div_le_div_of_nonneg_right hUV' hv₀.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (show (0:ℝ)<1/2 by norm_num) hv).trans_eq (by ring))

/-- Transport K=Tνq² using both the relative variance and the relative tilt. -/
theorem R43_window_K_ratio_numeric (F P e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hF : |F-1| ≤ e) (hP : |P-1| ≤ e) :
    |F*P^2-1| ≤ 5*e := by
  have hPm : |P| ≤ 5/4 := by
    have h := (abs_add_le (P-1) 1).trans (add_le_add hP (show |(1:ℝ)| ≤ 1 by norm_num))
    rw [sub_add_cancel] at h
    linarith only [h,he']
  have hP₂ : P^2 ≤ 2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hPm 2
    norm_num [sq_abs] at H
    linarith only [H]
  have hPp : |P+1| ≤ 3 := by
    have h := (abs_add_le P 1).trans (add_le_add hPm (show |(1:ℝ)| ≤ 1 by norm_num))
    linarith only [h]
  have hPa : |P^2-1| ≤ 3*e := by
    rw [show P^2-1=(P-1)*(P+1) by ring,abs_mul]
    exact (mul_le_mul hP hPp (abs_nonneg _) he).trans_eq (by ring)
  rw [show F*P^2-1=(F-1)*P^2+(P^2-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg P)]
  exact (add_le_add (mul_le_mul hF hP₂ (sq_nonneg _) he) hPa).trans_eq (by ring)

#print axioms R43_window_density_budget_numeric
#print axioms R43_window_relative_tilt_numeric
#print axioms R43_window_relative_variance
#print axioms R43_window_K_ratio_numeric
end StrongMaximalEndpoint
