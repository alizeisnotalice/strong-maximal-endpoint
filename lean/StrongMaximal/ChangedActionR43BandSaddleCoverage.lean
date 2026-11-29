import StrongMaximal.ChangedActionR43EarlyLeftRank

namespace StrongMaximalEndpoint
open Set

theorem R43_compact_signed_variance_cap (a θ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hθ : |θ| ≤ 1/12) :
    tiltedVariance a θ ≤ 10 := by
  let p := tiltedActionP a θ
  have hp : 0 ≤ p := tiltedActionP_nonneg a θ
  have hp' : p ≤ 1 := tiltedActionP_le_one a θ
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hq' : 1-p ≤ 1 := by linarith only [hp]
  have ha₂ : a^2 ≤ 4 := by
    have H := pow_le_pow_left₀ ha ha' 2
    norm_num at H
    exact H
  have hθ₀ : 1/2 ≤ 1-θ := by have H := (abs_le.mp hθ).2; linarith only [H]
  have hθp : 0<1-θ := by linarith only [hθ₀]
  have hInv : (1-θ)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hθp).2 (by linarith only [hθ₀])
  have hInv₂ := pow_le_pow_left₀ (inv_nonneg.mpr hθp.le) hInv 2
  have H := mul_le_mul (mul_le_mul ha₂ hp' hp (by norm_num)) hq' hq (by norm_num)
  unfold tiltedVariance
  change (1-θ)⁻¹^2+a^2*p*(1-p) ≤ 10
  have hInv' : ((1-θ)⁻¹)^2 ≤ 4 := hInv₂.trans_eq (by norm_num)
  have h4 : a^2*p*(1-p) ≤ 4 := H.trans_eq (by norm_num)
  linarith only [hInv',h4]

theorem R43_signed_saddle_mean_displacement (a θ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hθ : |θ| ≤ 1/12) :
    |saddleMean a θ-actionMean a| ≤ 10* |θ| := by
  let J := Icc (-(1/12:ℝ)) (1/12)
  have hd (x : ℝ) (hx : x∈J) : HasDerivAt (saddleMean a) (tiltedVariance a x) x :=
    R41_saddleMean_hasDerivAt_variance a x (hx.2.trans_lt (by norm_num))
  have hdJ (x : ℝ) (hx : x∈J) : ‖deriv (saddleMean a) x‖ ≤ 10 := by
    rw [(hd x hx).deriv,Real.norm_eq_abs,abs_of_pos (tiltedVariance_pos a x (hx.2.trans_lt (by norm_num)))]
    exact R43_compact_signed_variance_cap a x ha ha' (abs_le.mpr hx)
  have hT : θ∈J := abs_le.mp hθ
  have h₀ : (0:ℝ)∈J := by norm_num [J]
  have HM := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hd x hx).differentiableAt)
    hdJ (convex_Icc _ _) h₀ hT
  have hE : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  simpa only [hE,Real.norm_eq_abs,sub_zero] using HM

set_option maxHeartbeats 8000000 in
/-- Physical position relative to the current mean gives a genuine left
or right saddle, with uniform two-sided tilt bounds. -/
theorem R43_genuine_signed_saddle_covers_near_mean (a y : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hY : |y-actionMean a| ≤ 1/96) :
    ∃ θ : ℝ, y=saddleMean a θ ∧ |y-actionMean a|/10 ≤ |θ| ∧
      |θ| ≤ 2* |y-actionMean a| ∧
      (y<actionMean a → θ<0) ∧ (actionMean a<y → 0<θ) := by
  let m := actionMean a
  let d := |y-m|
  let J := Icc (-2*d) (2*d)
  have hd : 0 ≤ d := abs_nonneg _
  have hq : 2*d ≤ 1/48 := by unfold d m; linarith only [hY]
  have e₀ : saddleMean a 0=m := by unfold m; simp [saddleMean,actionMean,tiltedActionP]
  have hL := R36_signed_mean_window_lower a (-2*d) 0 (by linarith only [hq])
    (by norm_num) (by linarith only [hd])
  have hR := R36_signed_mean_window_lower a 0 (2*d) (by norm_num)
    (by linarith only [hq]) (by linarith only [hd])
  have hy₁ : saddleMean a (-2*d) ≤ y := by
    rw [e₀] at hL
    have H := neg_abs_le (y-m)
    change -d ≤ y-m at H
    linarith only [hL,H]
  have hy₂ : y ≤ saddleMean a (2*d) := by
    rw [e₀] at hR
    have H := le_abs_self (y-m)
    change y-m ≤ d at H
    linarith only [hR,H]
  have hG : ContinuousOn (saddleMean a) J := by
    intro θ hθ
    have H : θ ≤ 2*d := hθ.2
    exact (R41_saddleMean_hasDerivAt_variance a θ (by linarith only [hq,H])).continuousAt.continuousWithinAt
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc (show -2*d ≤ 2*d by linarith only [hd]) hG ⟨hy₁,hy₂⟩
  have hθa : |θ| ≤ 2*d := by
    refine abs_le.mpr ⟨?_,hθ.2⟩
    have H := hθ.1
    change -2*d ≤ θ at H
    linarith only [H]
  have hθ' : |θ| ≤ 1/12 := hθa.trans (hq.trans (by norm_num))
  have hU := R43_signed_saddle_mean_displacement a θ ha ha' hθ'
  rw [he] at hU
  have hU' : |y-actionMean a|/10 ≤ |θ| := (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2 (by linarith only [hU])
  refine ⟨θ,he.symm,hU',hθa,?_,?_⟩
  · intro h
    by_contra hh
    have hθ₀ : 0 ≤ θ := le_of_not_gt hh
    have HM := R36_signed_mean_window_lower a 0 θ (by norm_num) ((le_abs_self _).trans hθ') hθ₀
    change y < m at h
    rw [e₀,he] at HM
    linarith only [HM,h,hθ₀]
  · intro h
    by_contra hh
    have hθ₀ : θ ≤ 0 := le_of_not_gt hh
    have HM := R36_signed_mean_window_lower a θ 0 ((abs_le.mp hθ').1) (by norm_num) hθ₀
    change m < y at h
    rw [e₀,he] at HM
    linarith only [HM,h,hθ₀]

#print axioms R43_genuine_signed_saddle_covers_near_mean
end StrongMaximalEndpoint
