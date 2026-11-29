import StrongMaximal.ChangedActionDenominator

namespace StrongMaximalEndpoint

theorem R41_tail_cutoff_one_le {n : ℕ} (hn : (16:ℝ)^6 ≤ (n:ℝ)) :
    1 ≤ numericTiltedCutoff n := by
  rw [numericTiltedCutoff,le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  have h := Real.rpow_le_rpow (show (0:ℝ) ≤ 16^6 by positivity) hn
    (show (0:ℝ) ≤ 1/6 by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16) 6] at h
  norm_num at h ⊢
  exact h

/-- Two explicit sufficient conditions for the denominator floor:
a fixed lower bound on the time and a lower bound on time times tilt squared.
No aspect of the finite terminal parameter N enters these conditions. -/
theorem R41_denominator_gate (a θ : ℝ) {m : ℕ} (hm : 3 ≤ m)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((m+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((m+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((m+3:ℕ):ℝ))
    (hWidth : 4 ≤ ((m+3:ℕ):ℝ)*θ^2) :
    1 ≤ numericTiltedCutoff (m+3) ∧
    |tiltedSkewness a θ (m+3)| ≤ 1 ∧
    R41_zeroConst / ((m+3:ℕ):ℝ) ≤ Real.pi*halfNormalFloor ∧
    θ⁻¹ ≤ tiltedStandardDeviation a θ (m+3)/2 := by
  let t := m+3
  let s := tiltedStandardDeviation a θ t
  have hθ1 : θ < 1 := by linarith
  have ht : 0 < t := by dsimp [t]; omega
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have ht0 : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have hst : (t:ℝ) ≤ s^2 := by
    rw [tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0.le hθ1) ht0
  have h43 : 43 ≤ s := by
    apply le_of_not_gt
    intro h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 43+s by positivity)
    have hbound : (43:ℝ)^2 ≤ s^2 := hSkew.trans hst
    nlinarith only [hprod,hbound]
  have hb : |tiltedSkewness a θ t| ≤ 1 :=
    (tiltedSkewness_abs_le_invStd a θ ht ha hθ0.le hθ).trans
      ((div_le_iff₀ hs).mpr (by simpa using h43))
  have hx : 4 ≤ (s*θ)^2 := by
    have h := mul_le_mul_of_nonneg_right hst (sq_nonneg θ)
    rw [mul_pow]
    exact hWidth.trans h
  have hw : 2 ≤ s*θ := by
    apply le_of_not_gt
    intro h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 2+s*θ by positivity)
    nlinarith only [hprod,hx]
  refine ⟨R41_tail_cutoff_one_le hCut, hb,
    (div_le_iff₀ (by exact_mod_cast ht)).2 hErr, ?_⟩
  rw [← one_div,div_le_iff₀ hθ0]
  linarith only [hw, show s/2*θ = s*θ/2 by ring]

#print axioms R41_denominator_gate
end StrongMaximalEndpoint
