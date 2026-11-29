import StrongMaximal.ChangedActionR43ActualAdjacentWindow

namespace StrongMaximalEndpoint

/-- Transport the overshoot estimate to the actual predecessor's own tilt
and variance. The incoming saddle need not coincide with the new one. -/
theorem R43_predecessor_own_tilt_contact_sign
    (w T q q' ν Q Q' B U : ℝ) (hw : 1≤w) (hW : w^24=T)
    (hq' : 0<q') (hshift : q'≤(3/2)*q) (hupper : w^8*q≤U)
    (hν : 0<ν) (hν' : ν≤10) (hB : 0≤B) (hU : 0≤U)
    (hQ : 1/2≤Q) (hQ' : Q≤1)
    (hsmall : B/w^11≤1/4) (hgap : |Q'-Q|≤B/w^11) :
    let d' := Q'/(T*ν*q'^2)
    let δ := 90*U^2*B/w^3
    1/4≤Q' ∧ |Q'-Q|≤δ*d' ∧ -(δ*d')≤1-Q' := by
  intro d' δ
  have hp : 1/4≤Q' := by linarith only [hQ,hsmall,(abs_le.mp hgap).1]
  have h := mul_le_mul_of_nonneg_left hshift (show 0≤w^8 by positivity)
  have h' : w^8*q'≤(3/2)*U := by
    rw [show w^8*((3/2)*q)=(3/2)*(w^8*q) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left hupper (by norm_num))
  have H := R43_adjacent_window_contact_scale w q' T (2*Q') ν ((3/2)*U) B (|Q'-Q|) hw hq'
    hν hν' (by positivity) hB hW (by linarith only [hp]) h' hgap
  have HD : |Q'-Q|≤δ*d' := H.trans_eq (by unfold δ d'; ring)
  exact ⟨hp,HD,R43_predecessor_sign_from_ratio Q Q' d' δ hQ' HD⟩

/-- The noncontact predecessor retains a fixed positive margin in 1-Q. -/
theorem R43_predecessor_noncontact_margin (Q Q' e : ℝ) (hQ : Q≤1/2)
    (he : e≤1/4) (hgap : |Q'-Q|≤e) : Q'≤3/4 ∧ 1/4≤1-Q' := by
  have h := (abs_le.mp hgap).2
  exact ⟨by linarith only [hQ,he,h], by linarith only [hQ,he,h]⟩

/-- Place the actual logarithmic window and the summable physical clock
under the polynomial budgets of the adjacent comparison. -/
theorem R43_predecessor_window_clock_bounds
    (T K S q U x Δ : ℝ) (hT : 1≤T) (hK : 0≤K) (hS : 0≤S)
    (hq : 0<q) (hU : 0≤U)
    (hx : |x|≤K*Real.log T) (hΔ : |Δ|≤S*(Real.log T)^6/(Real.sqrt T)^3)
    (hlower : 1≤Real.sqrt T*q) (hupper : T*q^3≤U^3) :
    let w := T^((1:ℝ)/24)
    |x|≤(24*K)*w ∧ |Δ|≤24^6*S/w^3 ∧ w^12≤T*q ∧ w^8*q≤U := by
  intro w
  have hT₀ : 0≤T := le_trans (by norm_num) hT
  have hw : 1≤w := Real.one_le_rpow hT (by norm_num)
  have hw₀ : 0<w := by linarith only [hw]
  have he : w^24=T := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀,show (1:ℝ)/24*(24:ℕ)=1 by norm_num,Real.rpow_one]
  have hτ : Real.sqrt T=w^12 := by rw [← he,show w^24=(w^12)^2 by ring,Real.sqrt_sq (by positivity : 0≤w^12)]
  have hL : Real.log T≤24*w := by
    have H := Real.log_le_rpow_div hT₀ (show (0:ℝ)<1/24 by norm_num)
    change Real.log T≤w/(1/24) at H
    linarith only [H]
  have hL₀ : 0≤Real.log T := Real.log_nonneg hT
  refine ⟨hx.trans ((mul_le_mul_of_nonneg_left hL hK).trans_eq (by ring)), ?_,?_,?_⟩
  · have H := pow_le_pow_left₀ hL₀ hL 6
    rw [hτ] at hΔ
    refine hΔ.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hS)
      (by positivity)).trans ?_)
    have e : S*(24*w)^6/(w^12)^3=24^6*S/w^30 := by field_simp [hw₀.ne'] <;> ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hw (by decide))
  · rw [hτ] at hlower
    have h := mul_le_mul_of_nonneg_left hlower (show 0≤w^12 by positivity)
    calc
      _ = w^12*1 := by ring
      _ ≤ _ := h
      _ = _ := by rw [← he]; ring
  · apply (pow_le_pow_iff_left₀ (by positivity) hU (by decide : (3:ℕ)≠0)).1
    rw [mul_pow,← pow_mul,show (8:ℕ)*3=24 by decide,he]
    exact hupper

#print axioms R43_predecessor_own_tilt_contact_sign
#print axioms R43_predecessor_noncontact_margin
#print axioms R43_predecessor_window_clock_bounds
end StrongMaximalEndpoint
