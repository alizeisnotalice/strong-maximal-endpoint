import StrongMaximal.ChangedActionR43ContactWindowTransport

namespace StrongMaximalEndpoint

/-- Common-scale jets after moving from predecessor f,q to the current
f,q. Keep the spatial interpolation error relative to s+d. -/
theorem R43_contact_current_jet_rescale
    (s d e₁ e₂ δ F P X Y Z : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (he₁' : e₁ ≤ 1) (he₂' : e₂ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8)
    (hF : |F-1| ≤ δ) (hP : |P-1| ≤ δ)
    (hX : |X-(s+3*d)| ≤ e₁*(s+d)) (hY : |Y-(s+6*d)| ≤ e₂*(s+d))
    (hZ : |Z| ≤ 700*(s+d)) :
    |F*X-(s+3*d)| ≤ (e₁+4*δ)*(s+d) ∧
    |F*P*Y-(s+6*d)| ≤ (e₂+21*δ)*(s+d) ∧
    |F*P^2*Z| ≤ 1400*(s+d) := by
  have hH : 0 ≤ s+d := by positivity
  have hFm : |F| ≤ 5/4 := by
    have h := (abs_add_le (F-1) 1).trans (add_le_add hF (show |(1:ℝ)| ≤ 1 by norm_num))
    rw [sub_add_cancel] at h
    linarith only [h,hδ']
  have hPm : |P| ≤ 5/4 := by
    have h := (abs_add_le (P-1) 1).trans (add_le_add hP (show |(1:ℝ)| ≤ 1 by norm_num))
    rw [sub_add_cancel] at h
    linarith only [h,hδ']
  have hfP : |F*P-1| ≤ 3*δ := by
    rw [show F*P-1=(F-1)*P+(P-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have H := mul_le_mul hF hPm (abs_nonneg _) hδ
    linarith only [H,hP,hδ]
  have hXm : |X| ≤ 4*(s+d) := by
    have h := (abs_add_le (X-(s+3*d)) (s+3*d)).trans
      (add_le_add hX (show |s+3*d| ≤ s+3*d by rw [abs_of_nonneg (by positivity)]))
    rw [sub_add_cancel] at h
    have H := mul_le_mul_of_nonneg_right he₁' hH
    nlinarith only [h,H,hs,hd]
  have hYm : |Y| ≤ 7*(s+d) := by
    have h := (abs_add_le (Y-(s+6*d)) (s+6*d)).trans
      (add_le_add hY (show |s+6*d| ≤ s+6*d by rw [abs_of_nonneg (by positivity)]))
    rw [sub_add_cancel] at h
    have H := mul_le_mul_of_nonneg_right he₂' hH
    nlinarith only [h,H,hs,hd]
  have hM : |F*P^2| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg P),← sq_abs P]
    have h := pow_le_pow_left₀ (abs_nonneg _) hPm 2
    have H := mul_le_mul hFm h (sq_nonneg _) (show (0:ℝ)≤5/4 by norm_num)
    exact H.trans (by norm_num)
  refine ⟨?_,?_,?_⟩
  · rw [show F*X-(s+3*d)=(F-1)*X+(X-(s+3*d)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hF hXm (abs_nonneg _) hδ) hX).trans_eq (by ring)
  · rw [show F*P*Y-(s+6*d)=(F*P-1)*Y+(Y-(s+6*d)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hfP hYm (abs_nonneg _) (by positivity)) hY).trans_eq (by ring)
  · rw [abs_mul]
    exact (mul_le_mul hM hZ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Uniform short-window interpolation data imply a positive slope at
the Taylor anchor and absolute derivative bounds on the whole window. -/
theorem R43_window_contact_deriv_numeric
    (s d e X Y Z : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hH : 0<s+d)
    (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hX : |X-(s+3*d)| ≤ e*(s+d)) (hY : |Y-(s+6*d)| ≤ e*(s+d))
    (hZ : |Z| ≤ 1400*(s+d)) :
    (3/4)*(s+d) ≤ X ∧ X ≤ 4*(s+d) ∧ |Y| ≤ 7*(s+d) ∧ |Z| ≤ 1400*(s+d) ∧
      0<X ∧ Y^2/X ≤ ((1+2*e)^2/(1-2*e))*(s+12*d) := by
  have hE := mul_le_mul_of_nonneg_right he' hH.le
  have hL : (3/4)*(s+d) ≤ X := by nlinarith only [hE,(abs_le.mp hX).1,hd]
  have hU : X ≤ 4*(s+d) := by nlinarith only [hE,(abs_le.mp hX).2,hs,hd]
  have hV : |Y| ≤ 7*(s+d) := by
    have H := (abs_add_le (Y-(s+6*d)) (s+6*d)).trans
      (add_le_add hY (show |s+6*d| ≤ s+6*d by rw [abs_of_nonneg (by positivity)]))
    rw [sub_add_cancel] at H
    nlinarith only [H,hE,hs,hd]
  have hX' := hX.trans (mul_le_mul_of_nonneg_left (show s+d ≤ s+5*d by linarith only [hd]) he)
  have hY' := hY.trans (mul_le_mul_of_nonneg_left (show s+d ≤ s+12*d by linarith only [hd]) he)
  refine ⟨hL,hU,hV,hZ,?_⟩
  exact R43_contact_interpolation_perturbed s d e X Y hs hd
    (by linarith only [hH,hd]) he (by linarith only [he']) hX' hY'

#print axioms R43_contact_current_jet_rescale
#print axioms R43_window_contact_deriv_numeric
end StrongMaximalEndpoint
