import StrongMaximal.ChangedActionR43LeftDecay

namespace StrongMaximalEndpoint

noncomputable def R43_lateFloorConstant : ℝ :=
  1+(3/2:ℝ)*(384:ℝ)^9*(9:ℕ).factorial

theorem R43_gammaBump_late_poly (μ : ℝ) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (h4 : 4≤t) (ht : t≤N) (hCube : (N:ℝ)≤(t:ℝ)^3) (r : ℝ)
    (hr : r≤μ*(t:ℝ)) :
    R43_gammaBump N t r≤((3/2:ℝ)*(384:ℝ)^9*(9:ℕ).factorial)/(N:ℝ)^3 := by
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let y := (t:ℝ)/384
  have hy : 0<y := by unfold y; positivity
  have H := Real.pow_div_factorial_le_exp (x:=y) hy.le 9
  have hF : 0<((9:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos 9
  have HP := mul_le_mul_of_nonneg_right ((div_le_iff₀ hF).mp H) (Real.exp_pos (-y)).le
  have hE : Real.exp y*Real.exp (-y)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hEF := congrArg (fun v : ℝ => v*((9:ℕ).factorial:ℝ)) hE
  have HP' : y^9*Real.exp (-y)≤((9:ℕ).factorial:ℝ) := by nlinarith only [HP,hEF]
  have hPower := pow_le_pow_left₀ hN0.le hCube 3
  rw [← pow_mul] at hPower
  norm_num at hPower
  have hBound := mul_le_mul_of_nonneg_right hPower (Real.exp_pos (-y)).le
  have h384 : (t:ℝ)^9*Real.exp (-y) = 384^9*(y^9*Real.exp (-y)) := by unfold y; ring
  rw [h384] at hBound
  have htBound := hBound.trans (mul_le_mul_of_nonneg_left HP' (by positivity : (0:ℝ)≤384^9))
  have h := (le_div_iff₀ (pow_pos hN0 3)).mpr (by nlinarith only [htBound] :
    Real.exp (-y)*(N:ℝ)^3≤384^9*((9:ℕ).factorial:ℝ))
  refine (R43_gammaBump_exponential μ hμ h4 ht r hr).trans ?_
  have he : -(t:ℝ)/384 = -y := by unfold y; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤3/2)).trans_eq
    (by simp only [div_eq_mul_inv]; ring)

theorem R43_actual_late_left_switch (a ℓ α κ μ δ : ℝ) (s : ℕ→ℝ)
    {N t : ℕ} (h4 : 4≤t) (ht : t≤N) (hCube : (N:ℝ)≤(t:ℝ)^3)
    (r : ℝ) (ha : 0≤a) (ha3 : a≤3) (hμ : μ=1+Real.exp (-μ))
    (hα : 0≤α) (hκ : 0≤κ) (hs : 0 ≤ s t) (hδ : 0<δ)
    (hLog : 1≤Real.log (N:ℝ)) (hNsize : R43_lateFloorConstant≤δ*(N:ℝ))
    (hr : r≤(t:ℝ)*actionMean a)
    (hDev : 72*(t:ℝ)*Real.log (N:ℝ)≤((t:ℝ)*actionMean a-r)^2)
    (hFloor : δ*Real.log (N:ℝ)/(N:ℝ)^2≤κ-(μ-actionMean a)/(N:ℝ)) :
    R43_outer μ N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  have hN : 0<N := by omega
  have hT : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hT1 : 1≤(t:ℝ) := by exact_mod_cast (show 1≤t by omega)
  have hr' : r≤μ*(t:ℝ) := by
    have H := mul_le_mul_of_nonneg_left (show actionMean a≤μ from mean_action_le_mu hμ a) hT.le
    nlinarith only [hr,H]
  have hP := R43_leftProbability_gauss a ha ha3 (show 0<t by omega) r hr
  have hp : R43_leftProbability a t r≤1/(N:ℝ)^3 := by
    refine hP.trans ?_
    have hh : 3*Real.log (N:ℝ)≤((t:ℝ)*actionMean a-r)^2/(24*(t:ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hDev])
    calc
      _ ≤ Real.exp (-(3*Real.log (N:ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hh)
      _ = _ := by
        rw [Real.exp_neg,show (3:ℝ)*Real.log (N:ℝ)=((3:ℕ):ℝ)*Real.log (N:ℝ) by norm_num,
          Real.exp_nat_mul,Real.exp_log hNp,one_div]
  have hB := R43_gammaBump_late_poly μ hμ h4 ht hCube r hr'
  have hc : R43_leftProbability a t r+R43_gammaBump N t r≤ R43_lateFloorConstant/(N:ℝ)^3 := by
    unfold R43_lateFloorConstant
    rw [add_div]
    exact add_le_add hp hB
  apply (min_le_left _ _).trans
  apply R43_late_floor_switch a ℓ α κ μ s hN t r ha hμ hα hκ hs
  refine hc.trans ?_
  have h1 := div_le_div_of_nonneg_right hNsize (show 0≤(N:ℝ)^3 by positivity)
  have he : δ*(N:ℝ)/(N:ℝ)^3=δ/(N:ℝ)^2 := by field_simp
  rw [he] at h1
  have h2 := (mul_le_mul_of_nonneg_left hLog hδ.le)
  have h3 : δ/(N:ℝ)^2≤δ*Real.log (N:ℝ)/(N:ℝ)^2 := by
    exact div_le_div_of_nonneg_right (by simpa using h2) (sq_nonneg _)
  have h4' := h1.trans (h3.trans hFloor)
  refine h4'.trans ?_
  apply le_mul_of_one_le_right ?_ hT1
  exact (by positivity : 0≤δ*Real.log (N:ℝ)/(N:ℝ)^2).trans hFloor

#print axioms R43_gammaBump_late_poly
#print axioms R43_actual_late_left_switch
end StrongMaximalEndpoint
