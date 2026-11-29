import StrongMaximal.ChangedActionR44MatchedParameter
import StrongMaximal.ChangedActionR44MatchedGaussianScale

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

set_option maxHeartbeats 4500000 in
/-- The concrete shifted Gaussian center supplies every matching hypothesis
uniformly for all sufficiently large (integer) terminal horizons. -/
theorem R44_exact_matched_window (μ C δ ζ Λ : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hδ : 0<δ) (hζ : 0<ζ)
    (hΛ : 2+9*ζ/(μ/4) ≤ Λ) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℝ,
      1≤a ∧ a≤μ ∧ matchedEll a=μ-R44_exactMatchedDistance μ C N ∧
      |a-μ|≤δ ∧ |a-μ|≤R44_exactMatchedDistance μ C N ∧
      let b := actionMean a-a
      0≤b ∧ R44_exactMatchedDistance μ C N/3≤b ∧ b≤R44_exactMatchedDistance μ C N/2 ∧ |a-μ|≤2*b ∧ b^2≤μ*Real.log (N:ℝ)/(N:ℝ) ∧
      ζ*Real.log (N:ℝ)/(N:ℝ) ≤ Λ*b^2-(μ-actionMean a) := by
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₀ : 0<μ := by linarith only [hμ₁]
  let U := Real.sqrt μ
  have hU : 0<U := Real.sqrt_pos.2 hμ₀
  have hU₂ : U^2=μ := Real.sq_sqrt hμ₀.le
  obtain ⟨hxNorm,hxZero⟩ := R44_matched_distance_scale μ C hμ₀
  have hX₁ : ∀ᶠ N : ℕ in atTop, U/2<R44_exactMatchedDistance μ C N/
      Real.sqrt (Real.log (N:ℝ)/(N:ℝ)) :=
    hxNorm.eventually_const_lt (show U/2<U by linarith only [hU])
  have hX₂ : ∀ᶠ N : ℕ in atTop, R44_exactMatchedDistance μ C N/
      Real.sqrt (Real.log (N:ℝ)/(N:ℝ))<2*U :=
    hxNorm.eventually_lt_const (show U<2*U by linarith only [hU])
  have hmin : 0 < min δ (min 1 (μ-1)) := lt_min hδ (lt_min zero_lt_one (sub_pos.mpr hμ₁))
  have hg := hxZero.eventually_lt_const hmin
  filter_upwards [eventually_gt_atTop (1:ℕ), hX₁, hX₂, hg] with N hN hLo hHi hSmall
  let x := R44_exactMatchedDistance μ C N
  let L := Real.log (N:ℝ)/(N:ℝ)
  let V := Real.sqrt L
  have hN₁ : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hL : 0<L := div_pos (Real.log_pos hN₁) (by linarith only [hN₁])
  have hV : 0<V := Real.sqrt_pos.2 hL
  have hV₂ : V^2=L := Real.sq_sqrt hL.le
  have hxLo : U/2*V<x := (lt_div_iff₀ hV).1 hLo
  have hxHi : x<2*U*V := (div_lt_iff₀ hV).1 hHi
  have hx : 0<x := (mul_pos (half_pos hU) hV).trans hxLo
  obtain ⟨a,ha₁,haμ,he,hAx,hb₁,hb₂,hab,hLoss⟩ :=
    R44_exact_matched_action_parameter μ x hμ hx
      (hSmall.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hSmall.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let b := actionMean a-a
  have hb₀ : 0≤b := by linarith only [hb₁,hx]
  have hbLo : U/2*V≤3*b := by linarith only [hxLo,hb₁]
  have hbHi : b≤U*V := by linarith only [hxHi,hb₂]
  have hSq₁ := pow_le_pow_left₀ (show 0≤U/2*V by positivity) hbLo 2
  have hSq₂ := pow_le_pow_left₀ hb₀ hbHi 2
  rw [mul_pow,div_pow,hU₂,hV₂] at hSq₁
  rw [mul_pow,hU₂,hV₂] at hSq₂
  have hFloor : (μ/4)*L≤9*b^2 := by nlinarith only [hSq₁]
  have hDef := R44_matching_floor_budget Λ ζ (μ/4) b (μ-actionMean a) L
    hζ (by positivity) hL.le hFloor hLoss hΛ
  have hAδ : |a-μ|≤δ := hAx.trans (hSmall.le.trans (min_le_left _ _))
  exact ⟨a,ha₁,haμ,he,hAδ,hAx,hb₀,hb₁,hb₂,hab,by simpa only [L,mul_div_assoc] using hSq₂,
    by simpa only [L,mul_div_assoc] using hDef⟩

#print axioms R44_exact_matched_window
end StrongMaximalEndpoint
