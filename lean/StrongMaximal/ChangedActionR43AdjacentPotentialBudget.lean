import StrongMaximal.ChangedActionR43AdjacentWindowBudget

namespace StrongMaximalEndpoint

private theorem adjacent_div_pow_mono (w C : ℝ) (hw : 1≤w) (hC : 0≤C) (k : ℕ) (hk : 3≤k) :
    C/w^k≤C/w^3 :=
  div_le_div_of_nonneg_left hC (by positivity : 0<w^3) (pow_le_pow_right₀ hw hk)

set_option maxHeartbeats 7500000 in
/-- The potential movement after multiplying by q is O(w⁻¹¹), uniformly
on a short window, assuming the bounded clock increment at that scale.
The time coordinate satisfies w^24 = T, so w^12 = sqrt T. -/
theorem R43_adjacent_potential_budget_window
    (a0 a1 a2 c w q T n τ x y ℓ P K D U S L s : ℝ)
    (ha0 : 0≤a0) (ha1 : 0≤a1) (ha2 : 0≤a2) (hc : 0<c)
    (hw : 1≤w) (hq : 0<q) (hP : 0≤P) (hK : 0≤K) (hD : 0≤D)
    (hU : 0≤U) (hS : 0≤S) (hL : 0≤L) (hLW : L≤24*w)
    (hT : T=w^24) (hτ : τ=w^12) (hn : T≤17*n)
    (hx : |x|≤K*w) (hy : |y-ℓ|≤D*q) (hq' : w^8*q≤U) (hs : |s|≤S/w^3) :
    let X := K+11+(K^2+10)/2
    let Y := K+11
    let D₀ := (a0/τ^3)*(|x|+11)+((a0/τ^3)/2)*(x^2+10)
    let E₀ := (a1/n)*(|x|+11)
    let M := P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+
        P*L*(2*(E₀+a2*D₀)*τ/c)+P*a2/(T+1)+ |s|
    q*M≤U*(P*(2*D*U*K+K^2+(D*U)^2)+
      P*(48*(17*a1*Y+a2*a0*X)/c)+P*a2+S)/w^11 := by
  intro X Y D₀ E₀ M
  have hw₀ : 0<w := by linarith only [hw]
  have hT₀ : 0<T := by rw [hT]; positivity
  have hτ₀ : 0<τ := by rw [hτ]; positivity
  have hn₀ : 0<n := by linarith only [hT₀,hn]
  have hX₁ : |x|+11≤Y*w := by
    have H := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤11)
    unfold Y
    linarith only [hx,H]
  have hsq : x^2≤K^2*w^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hW₂ : 1≤w^2 := by simpa only [pow_zero] using (pow_le_pow_right₀ hw (by decide : (0:ℕ)≤2))
  have hW₁ : w≤w^2 := by simpa only [pow_one] using (pow_le_pow_right₀ hw (by decide : (1:ℕ)≤2))
  have hX₂ : |x|+11+(x^2+10)/2≤X*w^2 := by
    have h₁ := hX₁.trans (mul_le_mul_of_nonneg_left hW₁ (show 0≤Y by unfold Y; positivity))
    have h₂ := mul_le_mul_of_nonneg_left hW₂ (by norm_num : (0:ℝ)≤10)
    unfold X Y at *
    nlinarith only [h₁,hsq,h₂]
  have hq₈ : q≤U/w^8 := (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hq')
  have hY : |y-ℓ|≤D*U/w^8 := hy.trans ((mul_le_mul_of_nonneg_left hq₈ hD).trans_eq (by ring))
  have hB₁ : 2* |y-ℓ| * |x|≤(2*D*U*K)/w^3 := by
    calc
      _ ≤ (2*(D*U/w^8))*(K*w) := mul_le_mul
        (mul_le_mul_of_nonneg_left hY (by norm_num)) hx (abs_nonneg _) (by positivity)
      _ = (2*D*U*K)/w^7 := by field_simp [hw₀.ne'] <;> ring
      _ ≤ _ := adjacent_div_pow_mono w _ hw (by positivity) 7 (by decide)
  have hB₂ : x^2/T≤K^2/w^3 := by
    calc
      _ ≤ K^2*w^2/T := div_le_div_of_nonneg_right hsq hT₀.le
      _ = K^2/w^22 := by rw [hT]; field_simp [hw₀.ne'] <;> ring
      _ ≤ _ := adjacent_div_pow_mono w _ hw (by positivity) 22 (by decide)
  have hB₃ : (y-ℓ)^2≤(D*U)^2/w^3 := by
    calc
      _ ≤ (D*U/w^8)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hY 2
      _ = (D*U)^2/w^16 := by ring
      _ ≤ _ := adjacent_div_pow_mono w _ hw (by positivity) 16 (by decide)
  have hAuxD : D₀*τ≤a0*X/w^22 := by
    have he : D₀*τ=(a0/T)*(|x|+11+(x^2+10)/2) := by
      unfold D₀
      rw [hT,hτ]
      field_simp [hw₀.ne'] <;> ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hX₂ (by positivity)).trans_eq ?_
    rw [hT]
    field_simp [hw₀.ne'] <;> ring
  have hn' : 1/n≤17/T := (div_le_div_iff₀ hn₀ hT₀).2 (by simpa only [one_mul] using hn)
  have hAuxE : E₀*τ≤17*a1*Y/w^11 := by
    calc
      _ ≤ ((a1/n)*(Y*w))*τ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX₁ (by positivity)) hτ₀.le
      _ = (1/n)*(a1*(Y*w)*τ) := by ring
      _ ≤ (17/T)*(a1*(Y*w)*τ) := mul_le_mul_of_nonneg_right hn' (by unfold Y; positivity)
      _ = _ := by rw [hT,hτ]; field_simp [hw₀.ne'] <;> ring
  have hAuxD' : a0*X/w^22≤a0*X/w^11 :=
    div_le_div_of_nonneg_left (by unfold X; positivity) (by positivity)
      (pow_le_pow_right₀ hw (by decide))
  let V := 17*a1*Y+a2*a0*X
  have hV : 0≤V := by unfold V X Y; positivity
  have hAux : (E₀+a2*D₀)*τ≤V/w^11 := by
    have h := add_le_add hAuxE (mul_le_mul_of_nonneg_left (hAuxD.trans hAuxD') ha2)
    refine le_of_eq (by ring) |>.trans (h.trans_eq ?_)
    unfold V
    ring
  have hB₄ : L*(2*(E₀+a2*D₀)*τ/c)≤(48*V/c)/w^3 := by
    have hpre : 0≤2*(E₀+a2*D₀)*τ/c := by unfold E₀ D₀; positivity
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAux (by norm_num : (0:ℝ)≤2)) hc.le
    calc
      _ ≤ (24*w)*(2*(V/w^11)/c) := mul_le_mul hLW
        ((le_of_eq (show 2*(E₀+a2*D₀)*τ/c=2*((E₀+a2*D₀)*τ)/c by ring)).trans hm)
        hpre (by positivity)
      _ = (48*V/c)/w^10 := by field_simp [hw₀.ne',hc.ne'] <;> ring
      _ ≤ _ := adjacent_div_pow_mono w _ hw (by positivity) 10 (by decide)
  have hB₅ : P*a2/(T+1)≤P*a2/w^3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have H := pow_le_pow_right₀ hw (by decide : (3:ℕ)≤24)
    rw [hT]
    linarith only [H]
  let C := P*(2*D*U*K+K^2+(D*U)^2)+P*(48*V/c)+P*a2+S
  have hC : 0≤ C := by unfold C; positivity
  have hM₀ : 0≤M := by unfold M E₀ D₀; positivity
  have hM₁ : M≤C/w^3 := by
    have h := add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hB₁ hB₂) hB₃) hP)
      (mul_le_mul_of_nonneg_left hB₄ hP)) hB₅) hs
    refine le_of_eq (by unfold M; ring) |>.trans (h.trans_eq ?_)
    unfold C
    ring
  calc
    _ ≤ (U/w^8)*(C/w^3) := mul_le_mul hq₈ hM₁ hM₀ (by positivity)
    _ = _ := by unfold C V; ring

#print axioms R43_adjacent_potential_budget_window
end StrongMaximalEndpoint
