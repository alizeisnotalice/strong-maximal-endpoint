import StrongMaximal.ChangedActionR43GlobalGeometry

namespace StrongMaximalEndpoint

set_option maxHeartbeats 10500000 in
/-- Every point between the central natural tube and the early outer
switch is in the proven true negative-saddle band. -/
theorem R43_early_left_spatial_overlap (a y T A C : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hT : 1 ≤ T) (hA : 60 ≤ A) (hC : 0 ≤ C)
    (hy : y<actionMean a) (hSmall : C/(T+1)^((1:ℝ)/3) ≤ 1/96)
    (hLower : A*Real.sqrt ((1+Real.log T)/T) ≤ actionMean a-y)
    (hUpper : actionMean a-y ≤ C/(T+1)^((1:ℝ)/3)) :
    ∃ q : ℝ, 0<q ∧ q ≤ 1/48 ∧ y=saddleMean a (-q) ∧
      36*Real.log T ≤ T*q^2 ∧ T*q^3 ≤ (2*C)^3 := by
  let d := actionMean a-y
  let β := Real.sqrt ((1+Real.log T)/T)
  have hd : 0<d := sub_pos.mpr hy
  have hAbs : |y-actionMean a|=d := by rw [abs_of_neg (sub_neg.mpr hy),neg_sub]
  obtain ⟨θ,hθ,h₁,h₂,hneg,_⟩ := R43_genuine_signed_saddle_covers_near_mean a y ha ha'
    (by rw [hAbs]; exact hUpper.trans hSmall)
  have hθ₀ := hneg hy
  rw [hAbs,abs_of_neg hθ₀] at h₁ h₂
  let q := -θ
  have hp : 0<q := neg_pos.mpr hθ₀
  have hq : q ≤ 1/48 := by
    have hh := mul_le_mul_of_nonneg_left (hUpper.trans hSmall) (show (0:ℝ) ≤ 2 by norm_num)
    change q ≤ 2*d at h₂
    exact h₂.trans (hh.trans_eq (by norm_num))
  have he : y=saddleMean a (-q) := by unfold q; rw [neg_neg]; exact hθ
  have hTp : 0<T := by linarith only [hT]
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have hβ : 0 ≤ β := by unfold β; positivity
  have hqβ : 6*β ≤ q := by
    have H := mul_le_mul_of_nonneg_right hA hβ
    change d/10 ≤ q at h₁
    change A*β ≤ d at hLower
    nlinarith only [h₁,hLower,H]
  have hβ₂ : β^2=(1+Real.log T)/T := Real.sq_sqrt (by positivity)
  have hq₂ := pow_le_pow_left₀ (show 0 ≤ 6*β by positivity) hqβ 2
  rw [mul_pow,hβ₂] at hq₂
  have hP : 36*(1+Real.log T) ≤ T*q^2 := by
    rw [show (6:ℝ)^2*((1+Real.log T)/T)=36*(1+Real.log T)/T by ring] at hq₂
    have J := (div_le_iff₀ hTp).1 hq₂
    nlinarith only [J]
  let w := (T+1)^((1:ℝ)/3)
  have hw : 0<w := by unfold w; positivity
  have hw₃ : w^3=T+1 := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0≤T+1),show (1:ℝ)/3*(3:ℕ)=1 by norm_num,Real.rpow_one]
  have hqw : q*w ≤ 2*C := by
    have H := mul_le_mul_of_nonneg_left hUpper (show (0:ℝ) ≤ 2 by norm_num)
    change q ≤ 2*d at h₂
    exact (le_div_iff₀ hw).1 (h₂.trans (H.trans_eq (by ring)))
  have hq₃ : (T+1)*q^3 ≤ (2*C)^3 := by
    have J := pow_le_pow_left₀ (show 0 ≤ q*w by positivity) hqw 3
    rw [mul_pow,hw₃] at J
    nlinarith only [J]
  have hUp : T*q^3 ≤ (2*C)^3 := by
    have H := mul_le_mul_of_nonneg_right (show T ≤ T+1 by linarith) (show 0 ≤ q^3 by positivity)
    exact H.trans hq₃
  exact ⟨q,hp,hq,he,by linarith only [hP],hUp⟩

set_option maxHeartbeats 8500000 in
/-- The right moderate band starts before the end of the physical
central tube and extends to the chosen small fixed right interface. -/
theorem R43_right_spatial_overlap (a μ y T A C E R : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hT : 1 ≤ T) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hA : 10*Real.sqrt R ≤ A) (hA' : 10*C ≤ A)
    (hy : actionMean a<y) (hY : y-actionMean a ≤ 1/96)
    (hSmall : 2*(y-actionMean a) ≤ E)
    (hLower : A*Real.sqrt ((1+Real.log T)/T) ≤ y-actionMean a)
    (hMatch : |a-μ| ≤ C*Real.sqrt ((1+Real.log T)/T)) :
    ∃ θ : ℝ, 0<θ ∧ θ ≤ E ∧ y=saddleMean a θ ∧ |a-μ| ≤ θ ∧
      R*(1+Real.log T) ≤ T*θ^2 := by
  let d := y-actionMean a
  let β := Real.sqrt ((1+Real.log T)/T)
  have hAbs : |y-actionMean a|=d := abs_of_pos (sub_pos.mpr hy)
  obtain ⟨θ,he,h₁,h₂,_,hPos⟩ := R43_genuine_signed_saddle_covers_near_mean a y ha ha' (by rwa [hAbs])
  have hθ := hPos hy
  rw [hAbs,abs_of_pos hθ] at h₁ h₂
  have hβ : 0 ≤ β := by unfold β; positivity [Real.log_nonneg hT]
  have hβ₂ : β^2=(1+Real.log T)/T := Real.sq_sqrt (by positivity [Real.log_nonneg hT])
  change A*β ≤ d at hLower
  have h₃ : Real.sqrt R*β ≤ θ := by
    have H := mul_le_mul_of_nonneg_right hA hβ
    nlinarith only [H,hLower,h₁]
  have h₄ : C*β ≤ θ := by
    have H := mul_le_mul_of_nonneg_right hA' hβ
    nlinarith only [H,hLower,h₁]
  have H := pow_le_pow_left₀ (show 0 ≤ Real.sqrt R*β by positivity) h₃ 2
  rw [mul_pow,Real.sq_sqrt hR,hβ₂] at H
  have hTp : 0<T := by linarith only [hT]
  have e : R*((1+Real.log T)/T)=R*(1+Real.log T)/T := by ring
  rw [e] at H
  exact ⟨θ,hθ,h₂.trans hSmall,he,hMatch.trans h₄,((div_le_iff₀ hTp).1 H).trans_eq (by ring)⟩

#print axioms R43_early_left_spatial_overlap
#print axioms R43_right_spatial_overlap
end StrongMaximalEndpoint
