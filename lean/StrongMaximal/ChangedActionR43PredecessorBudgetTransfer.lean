import StrongMaximal.ChangedActionR43ActualWindowGeometry
import StrongMaximal.ChangedActionR43PhysicalNoncontactGlue

namespace StrongMaximalEndpoint

set_option maxHeartbeats 7400000 in
/-- All predecessor saddle hypotheses, except the analytic error bound,
follow from slightly strengthened *current* hypotheses. This removes
point-dependent gates from the uniform window theorem. -/
theorem R43_own_saddle_base_gates (a T q q' N H : ℝ)
    (ha : 0 ≤ a) (hT : 0<T) (hN : 0 ≤ N) (hq : 0<q) (hq₀ : q ≤ 1/48)
    (hqL : q/2 ≤ q') (hqU : q' ≤ (3/2)*q)
    (hsc : |(1+(3/2)*q)*a| ≤ 3) (hGate : 2*(1+(3/2)*q) ≤ N*(q/2))
    (hW : 4 ≤ Real.sqrt T*q) (hH : 0 ≤ H) (hM : H/(T*(q/2)^2) ≤ 1/2) :
    0<q' ∧ q' ≤ 1/12 ∧ |(1+q')*a| ≤ 3 ∧ 2*(1+q') ≤ N*q' ∧
      H/(T*q'^2) ≤ 1/2 ∧ 2 ≤ Real.sqrt T*q' ∧ 1 ≤ T*tiltedVariance a (-q')*q'^2 := by
  have hp : 0<q' := (by positivity : 0<q/2).trans_le hqL
  have hp' : q' ≤ 1/12 := by linarith only [hqU,hq₀]
  have hsc' : |(1+q')*a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hqU]) ha).trans ((le_abs_self _).trans hsc)
  have hGate' : 2*(1+q') ≤ N*q' := by
    have Hl := mul_le_mul_of_nonneg_left hqL hN
    linarith only [hGate,hqU,Hl]
  have hH' : H/(T*q'^2) ≤ 1/2 :=
    (div_le_div_of_nonneg_left hH (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqL 2) hT.le)).trans hM
  have hW' : 2 ≤ Real.sqrt T*q' := by
    have h := mul_le_mul_of_nonneg_left hqL (Real.sqrt_nonneg T)
    linarith only [h,hW]
  have hV : 1/2 ≤ tiltedVariance a (-q') := R36_signed_saddle_variance_half a (-q')
    (by simpa only [abs_neg,abs_of_pos hp] using hp')
  have hSq : 4 ≤ T*q'^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hW' 2
    rw [mul_pow,Real.sq_sqrt hT.le] at h
    norm_num at h
    exact h
  have hK : 1 ≤ T*tiltedVariance a (-q')*q'^2 := by
    have H := mul_le_mul hV hSq (by norm_num) (by positivity)
    nlinarith only [H]
  exact ⟨hp,hp',hsc',hGate',hH',hW',hK⟩

theorem R43_own_saddle_contact_gates (T q q' l U L : ℝ)
    (hT : 0<T) (hq : 0<q) (hL : 0<l) (hU : 0 ≤ U)
    (hqL : q/2 ≤ q') (hqU : q' ≤ (3/2)*q)
    (hLo : l^3 ≤ T*q^3) (hUp : T*q^3 ≤ U^3)
    (hTr : |L| ≤ (q/2)/T^((1:ℝ)/12)) :
    (l/2)^3 ≤ T*q'^3 ∧ T*q'^3 ≤ ((3/2)*U)^3 ∧
      |L| ≤ q'/T^((1:ℝ)/12) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ q/2) hqL 3) hT.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ q' from (by positivity : 0 ≤ q/2).trans hqL) hqU 3) hT.le
  refine ⟨?_,?_,hTr.trans (div_le_div_of_nonneg_right hqL (by positivity))⟩
  · have H := mul_le_mul_of_nonneg_right hLo (show (0:ℝ) ≤ (1/2)^3 by norm_num)
    nlinarith only [H,h₁]
  · have H := mul_le_mul_of_nonneg_right hUp (show (0:ℝ) ≤ (3/2)^3 by norm_num)
    nlinarith only [H,h₂]

#print axioms R43_own_saddle_base_gates
#print axioms R43_own_saddle_contact_gates
end StrongMaximalEndpoint
