import StrongMaximal.ChangedActionR43PredecessorBudgetTransfer

namespace StrongMaximalEndpoint

/-- Scalar monotonic majorants for all analytic contact and noncontact
budgets over the actual tilt interval q/2 ≤ q' ≤ 3q/2. -/
theorem R43_window_common_reciprocals (T τ q p N H : ℝ)
    (hT : 0<T) (hτ : 0<τ) (hq : 0<q) (hN : 0<N) (hH : 0 ≤ H)
    (hp : q/2 ≤ p) :
    1/(Real.sqrt T*p) ≤ 1/(Real.sqrt T*(q/2)) ∧
    1/(N*p) ≤ 1/(N*(q/2)) ∧
    1/(T*p^2) ≤ 1/(T*(q/2)^2) ∧
    H/(T*p^2) ≤ H/(T*(q/2)^2) ∧
    1/(T*p) ≤ 1/(T*(q/2)) ∧
    1/(τ^2*p) ≤ 1/(τ^2*(q/2)) ∧
    1/(τ^3*p^2) ≤ 1/(τ^3*(q/2)^2) := by
  have hq₀ : 0<q/2 := by positivity
  have hp₂ := pow_le_pow_left₀ hq₀.le hp 2
  have L (k : ℝ) (hk : 0<k) : 1/(k*p) ≤ 1/(k*(q/2)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hp hk.le)
  have J (m k : ℝ) (hm : 0 ≤ m) (hk : 0<k) : m/(k*p^2) ≤ m/(k*(q/2)^2) :=
    div_le_div_of_nonneg_left hm (by positivity) (mul_le_mul_of_nonneg_left hp₂ hk.le)
  exact ⟨L _ (Real.sqrt_pos.mpr hT),L _ hN,J _ _ zero_le_one hT,J _ _ hH hT,
    L _ hT,L _ (by positivity),J _ _ zero_le_one (by positivity)⟩

set_option maxHeartbeats 9200000 in
theorem R43_window_contact_error_majorant
    (a T q p N z H C₀ C₁ C₂ M : ℝ)
    (hT : 0<T) (hq : 0<q) (hN : 0<N) (hz : 0<z) (hH : 0 ≤ H)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hp : q/2 ≤ p) (hpU : p ≤ (3/2)*q) (hp' : p ≤ 1/12) :
    let W := Real.sqrt T*p
    let J := H/(T*p^2)
    let eA := C₂/W+J+p+1/(N*p)
    let e := C₀*(1/T+p+1/(N*p)+1/(T*p^2)+1/W)+C₁*(1/W+J)*(1+1/W)+12*(M/z)
    let η := 129*eA+2*e+20/(T*tiltedVariance a (-p)*p^2)
    let W₀ := Real.sqrt T*(q/2)
    let J₀ := H/(T*(q/2)^2)
    let E := 129*(C₂/W₀+J₀+(3/2)*q+1/(N*(q/2)))+
      2*(C₀*(1/T+(3/2)*q+1/(N*(q/2))+1/(T*(q/2)^2)+1/W₀)+
        C₁*(1/W₀+J₀)*(1+1/W₀)+12*(M/z))+40/(T*(q/2)^2)
    η ≤ E := by
  intro W J eA e η W₀ J₀ E
  have hp₀ : 0<p := (by positivity : 0<q/2).trans_le hp
  obtain ⟨hW,hN',hT',hJ,_,_,_⟩ := R43_window_common_reciprocals T 1 q p N H hT
    (by norm_num) hq hN hH hp
  have hW₀ : 1/W ≤ 1/W₀ := hW
  have hJ₀ : J ≤ J₀ := hJ
  have hW₂ : C₂/W ≤ C₂/W₀ := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hW₀) hC₂
  have hA : eA ≤ C₂/W₀+J₀+(3/2)*q+1/(N*(q/2)) :=
    add_le_add (add_le_add (add_le_add hW₂ hJ₀) hpU) hN'
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (1/T)) hpU) hN') hT') hW₀) hC₀
  have h₂ : C₁*(1/W+J)*(1+1/W) ≤ C₁*(1/W₀+J₀)*(1+1/W₀) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hW₀ hJ₀) hC₁)
      (add_le_add (le_refl 1) hW₀) (by positivity) (by positivity)
  have he : e ≤ C₀*(1/T+(3/2)*q+1/(N*(q/2))+1/(T*(q/2)^2)+1/W₀)+
      C₁*(1/W₀+J₀)*(1+1/W₀)+12*(M/z) :=
    add_le_add (add_le_add h₁ h₂) le_rfl
  have hv : 1/2 ≤ tiltedVariance a (-p) := R36_signed_saddle_variance_half a (-p)
    (by simpa only [abs_neg,abs_of_pos hp₀] using hp')
  have hK : (T*(q/2)^2)/2 ≤ T*tiltedVariance a (-p)*p^2 := by
    have H := mul_le_mul hv (pow_le_pow_left₀ (by positivity : 0 ≤ q/2) hp 2) (by positivity) (by positivity)
    have H' := mul_le_mul_of_nonneg_left H hT.le
    nlinarith only [H']
  have hLast : 20/(T*tiltedVariance a (-p)*p^2) ≤ 40/(T*(q/2)^2) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hK).trans_eq ?_
    ring
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
    (mul_le_mul_of_nonneg_left he (by norm_num))) hLast

set_option maxHeartbeats 8500000 in
theorem R43_window_noncontact_error_majorant
    (T τ q p N H C₀ C₁ C₂ P D : ℝ)
    (hT : 1 ≤ T) (hτ : 0<τ) (hq : 0<q) (hN : 0<N) (hH : 0 ≤ H)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hp : q/2 ≤ p) (hpU : p ≤ (3/2)*q) :
    let W := Real.sqrt T*p
    let J := H/(T*p^2)
    let eA := C₀/W+J+p+1/(N*p)
    let eF := C₁/W
    let e₁ := 2*P*D*p+P*C₂*Real.log T/τ
    let e₂ := 2*P/(T*p)+P*C₂*Real.log T/(τ^2*p)
    let e₃ := P*C₂*Real.log T/(τ^3*p^2)
    let W₀ := Real.sqrt T*(q/2)
    let J₀ := H/(T*(q/2)^2)
    let E := 129*(C₀/W₀+J₀+(3/2)*q+1/(N*(q/2))+C₁/W₀)+
      (3*P*D*q+P*C₂*Real.log T/τ)+
      (2*P/(T*(q/2))+P*C₂*Real.log T/(τ^2*(q/2)))+
      P*C₂*Real.log T/(τ^3*(q/2)^2)
    129*(eA+eF)+e₁+e₂+e₃ ≤ E := by
  intro W J eA eF e₁ e₂ e₃ W₀ J₀ E
  have hT₀ : 0<T := by linarith only [hT]
  obtain ⟨hW,hN',_,hJ,hQ,hQ₂,hQ₃⟩ := R43_window_common_reciprocals T τ q p N H hT₀
    hτ hq hN hH hp
  have hW₀ : 1/W ≤ 1/W₀ := hW
  have hJ₀ : J ≤ J₀ := hJ
  have hC (C : ℝ) (hC : 0 ≤ C) : C/W ≤ C/W₀ := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hW₀) hC
  have hA : eA≤C₀/W₀+J₀+(3/2)*q+1/(N*(q/2)) :=
    add_le_add (add_le_add (add_le_add (hC C₀ hC₀) hJ₀) hpU) hN'
  have hLog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hE₁ : e₁ ≤ 3*P*D*q+P*C₂*Real.log T/τ := by
    have H := mul_le_mul_of_nonneg_left hpU (show 0 ≤ 2*P*D by positivity)
    unfold e₁
    nlinarith only [H]
  have hE₂ : e₂ ≤ 2*P/(T*(q/2))+P*C₂*Real.log T/(τ^2*(q/2)) := by
    unfold e₂
    exact add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp hT₀.le))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity)))
  have hE₃ : e₃ ≤ P*C₂*Real.log T/(τ^3*(q/2)^2) := by
    unfold e₃
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ q/2) hp 2) (by positivity))
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA (hC C₁ hC₁))
    (by norm_num)) hE₁) hE₂) hE₃

#print axioms R43_window_common_reciprocals
#print axioms R43_window_contact_error_majorant
#print axioms R43_window_noncontact_error_majorant
end StrongMaximalEndpoint
