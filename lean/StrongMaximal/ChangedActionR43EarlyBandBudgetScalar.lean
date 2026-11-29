import StrongMaximal.ChangedActionR43EarlyBandElementary

namespace StrongMaximalEndpoint

set_option maxHeartbeats 15000000 in
/-- Consume the simultaneous elementary bounds in the exact scalar
formulas used by the whole-window theorem. -/
theorem R43_early_band_window_scalar_rates
    (T N q τ w z u B C₀ C₁ C₂ M D₀ D₁ D₂ P P₀ D H₀ : ℝ)
    (hT : 1 ≤ T) (hN : 0<N) (hq : 0<q) (hτ : 0<τ) (hw : 1 ≤ w) (hz : 0<z)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hP : 0 ≤ P) (hP' : P ≤ P₀) (hD : 0 ≤ D) (hH₀ : 0 ≤ H₀)
    (hw₁ : 1/w ≤ u) (hq' : q ≤ u) (hT₁ : 1/T ≤ u) (hz₁ : 1/z ≤ u)
    (hNq : 1/(N*(q/2)) ≤ u) (hQ : 1/(T*(q/2)^2) ≤ u) (hQ₁ : 1/(T*(q/2)) ≤ u)
    (hW : 1/(Real.sqrt T*(q/2)) ≤ u) (hLog₁ : Real.log T/τ ≤ 120*u)
    (hLog₂ : Real.log T/(τ^2*(q/2)) ≤ 600*u)
    (hLog₃ : Real.log T/(τ^3*(q/2)^2) ≤ 3000*u) :
    let W := Real.sqrt T*(q/2)
    let H := H₀/(T*(q/2)^2)
    let p := (3/2:ℝ)*q
    let Nq := 1/(N*(q/2))
    let I := 1/T+p+Nq+1/(T*(q/2)^2)+1/W
    let E := 129*(C₂/W+H+p+Nq)+
        2*(C₀*I+C₁*(1/W+H)*(1+1/W)+12*(M/z))+40/(T*(q/2)^2)
    let Y := 129*(D₀/W+H+p+Nq+D₁/W)+
        (3*P*(2*D+1)*q+P*D₂*Real.log T/τ)+
        (2*P/(T*(q/2))+P*D₂*Real.log T/(τ^2*(q/2)))+
        P*D₂*Real.log T/(τ^3*(q/2)^2)
    let K₁ := 129*(C₂+H₀+5/2)+2*((11/2)*C₀+2*C₁*(1+H₀)+12*M)+40
    let K₂ := 129*(D₀+H₀+D₁+5/2)+3*P₀*(2*D+1)+3720*P₀*D₂+2*P₀
    B/w^3 ≤ B*u ∧ H ≤ H₀*u ∧ I ≤ (11/2)*u ∧ E ≤ K₁*u ∧ Y ≤ K₂*u := by
  intro W H p Nq I E Y K₁ K₂
  have hT₀ : 0<T := by linarith only [hT]
  have hw₀ : 0<w := by linarith only [hw]
  have hP₀ : 0 ≤ P₀ := hP.trans hP'
  have hH : H ≤ H₀*u := by
    have H' := mul_le_mul_of_nonneg_left hQ hH₀
    exact (show H=H₀*(1/(T*(q/2)^2)) by unfold H; ring).le.trans H'
  have hI : I ≤ (11/2)*u := by unfold I p Nq; nlinarith only [hT₁,hq',hNq,hQ,hW]
  have hh (C : ℝ) (hC : 0 ≤ C) : C/W ≤ C*u := by
    have H := mul_le_mul_of_nonneg_left hW hC
    exact (show C/W=C*(1/W) by ring).le.trans H
  have hE₀ : C₂/W+H+p+Nq ≤ (C₂+H₀+5/2)*u := by
    have H' := hh C₂ hC₂
    unfold p Nq
    nlinarith only [H',hH,hq',hNq]
  have hE₁ : C₁*(1/W+H)*(1+1/W) ≤ 2*C₁*(1+H₀)*u := by
    have hA : 1/W+H ≤ (1+H₀)*u := by nlinarith only [hW,hH]
    have hB : 1+1/W ≤ 2 := by linarith only [hW,hu']
    have H' := mul_le_mul (mul_le_mul_of_nonneg_left hA hC₁) hB (by positivity) (by positivity)
    exact H'.trans_eq (by ring)
  have hE₂ : 12*(M/z) ≤ 12*M*u := by
    have H' := mul_le_mul_of_nonneg_left hz₁ (show 0 ≤ 12*M by positivity)
    exact (show 12*(M/z)=(12*M)*(1/z) by ring).le.trans H'
  have hE₃ : 40/(T*(q/2)^2) ≤ 40*u := by
    exact (show 40/(T*(q/2)^2)=(40:ℝ)*(1/(T*(q/2)^2)) by ring).le.trans
      (mul_le_mul_of_nonneg_left hQ (by norm_num))
  have hE : E ≤ K₁*u := by
    have H' := mul_le_mul_of_nonneg_left hI hC₀
    unfold E K₁
    nlinarith only [hE₀,hE₁,hE₂,hE₃,H']
  have hY₀ : D₀/W+H+p+Nq+D₁/W ≤ (D₀+H₀+D₁+5/2)*u := by
    have H₀' := hh D₀ hD₀
    have H₁' := hh D₁ hD₁
    unfold p Nq
    nlinarith only [H₀',H₁',hH,hq',hNq]
  have hZ₀ : 3*P*(2*D+1)*q ≤ 3*P₀*(2*D+1)*u := by
    have H := mul_le_mul hP' hq' hq.le hP₀
    have J := mul_le_mul_of_nonneg_left H (show 0 ≤ 3*(2*D+1) by positivity)
    nlinarith only [J]
  have hZ₁ : 2*P/(T*(q/2)) ≤ 2*P₀*u := by
    have H := mul_le_mul hP' hQ₁ (by positivity) hP₀
    have J := mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 2 by norm_num)
    refine le_of_eq (by ring) |>.trans (J.trans_eq (by ring))
  have hlog (x m : ℝ) (hx : 0<x) (hr : Real.log T/x ≤ m*u) :
      P*D₂*Real.log T/x ≤ P₀*D₂*(m*u) := by
    have hP₂ := mul_le_mul_of_nonneg_right hP' hD₂
    have H := mul_le_mul hP₂ hr (div_nonneg (Real.log_nonneg hT) hx.le) (by positivity)
    exact (show P*D₂*Real.log T/x=(P*D₂)*(Real.log T/x) by ring).le.trans H
  have hZ₂ := hlog τ 120 hτ hLog₁
  have hZ₃ := hlog (τ^2*(q/2)) 600 (by positivity) hLog₂
  have hZ₄ := hlog (τ^3*(q/2)^2) 3000 (by positivity) hLog₃
  have hY : Y ≤ K₂*u := by
    unfold Y K₂
    nlinarith only [hY₀,hZ₀,hZ₁,hZ₂,hZ₃,hZ₄]
  have hInv : 1/w^3 ≤ 1/w := by
    refine div_le_div_of_nonneg_left zero_le_one hw₀ ?_
    simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : (1:ℕ) ≤ 3)
  have hDel := mul_le_mul_of_nonneg_left (hInv.trans hw₁) hB
  exact ⟨(show B/w^3=B*(1/w^3) by ring).le.trans hDel,hH,hI,hE,hY⟩

#print axioms R43_early_band_window_scalar_rates
end StrongMaximalEndpoint
