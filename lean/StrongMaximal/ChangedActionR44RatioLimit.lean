import StrongMaximal.ChangedActionR44ActualAuxRatio
import StrongMaximal.ChangedActionCubicCancellation
import StrongMaximal.ChangedActionR43BandSaddleCoverage

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

theorem R44_eventual_negative_matched_saddle (a : ℝ)
    (ha : 0≤a) (ha' : a≤2) (hb : 0 < actionMean a-a)
    (hb' : 2*(actionMean a-a)≤1/96) :
    ∃ q : ℝ, 0<q ∧ (actionMean a-a)/5≤q ∧ q≤4*(actionMean a-a) ∧ q≤1/12 ∧
      |(1+q)*a|≤3 ∧ matchedEll a=saddleMean a (-q) := by
  let b := actionMean a-a
  have d : matchedEll a-actionMean a=-(2*b) := by unfold matchedEll b; ring
  have hδ : |matchedEll a-actionMean a|≤1/96 := by
    rwa [d,abs_neg,abs_of_nonneg (by positivity : 0≤2*b)]
  have hY : matchedEll a<actionMean a := by
    have H : 0<b := hb
    linarith only [d,H]
  obtain ⟨θ,hθ,hL,hU,hs,_⟩ := R43_genuine_signed_saddle_covers_near_mean a (matchedEll a) ha ha' hδ
  have hn := hs hY
  rw [abs_of_neg hn,d,abs_neg,abs_of_nonneg (by positivity : 0≤2*b)] at hU
  rw [abs_of_neg hn,d,abs_neg,abs_of_nonneg (by positivity : 0≤2*b)] at hL
  have hq : 0 < -θ := neg_pos.mpr hn
  have hq' : -θ≤1/12 := by linarith only [hU,hb']
  have hqa : |(1+ -θ)*a|≤3 := by
    rw [abs_of_nonneg (by positivity : 0≤(1+ -θ)*a)]
    have hh := mul_le_mul (show 1+ -θ≤13/12 by linarith only [hq']) ha' ha (by norm_num)
    linarith only [hh]
  exact ⟨-θ,hq,by linarith only [hL],by linarith only [hU],hq',hqa,by simpa only [neg_neg] using hθ⟩

theorem R44_actual_tilted_variance_limit (a θ : ℕ→ℝ) (μ : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ)) (hθ : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun n => tiltedVariance (a n) (θ n)) atTop (𝓝 μ) := by
  have hp : Tendsto (fun n => actionP (a n)) atTop (𝓝 (actionP μ)) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).add (Real.continuous_exp.continuousAt.tendsto.comp ha)
    have hD : 1+Real.exp μ≠0 := by positivity
    simpa only [actionP,Function.comp_def] using H.inv₀ hD
  have he : Tendsto (fun n => Real.exp (a n*θ n)) atTop (𝓝 1) := by
    have H := ha.mul hθ
    rw [mul_zero] at H
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp H
  have hp' : Tendsto (fun n => tiltedActionP (a n) (θ n)) atTop (𝓝 (actionP μ)) := by
    have hD := (tendsto_const_nhds (x:=(1:ℝ))).add (hp.mul (he.sub_const 1))
    have hN := hp.mul he
    simp only [sub_self,mul_zero,add_zero,mul_one] at hD hN
    have H := hN.div hD (one_ne_zero : (1:ℝ)≠0)
    change Tendsto (fun n : ℕ => (actionP (a n)*Real.exp (a n*θ n))/
      (1+actionP (a n)*(Real.exp (a n*θ n)-1))) atTop (𝓝 (actionP μ/1)) at H
    simpa only [tiltedActionP,div_one] using H
  have hI : Tendsto (fun n => (1-θ n)⁻¹) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub hθ
    rw [sub_zero] at H
    simpa only [inv_one] using H.inv₀ (one_ne_zero : (1:ℝ)≠0)
  have hW := (hI.pow 2).add (((ha.pow 2).mul hp').mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hp'))
  rw [one_pow] at hW
  have e : tiltedVariance μ 0=1+μ^2*actionP μ*(1-actionP μ) := by
    simp [tiltedVariance, tiltedActionP]
  rw [← e,(R41_zeroTilt_optimal_coefficients μ hμ).2.1] at hW
  exact hW

set_option maxHeartbeats 5200000 in
/-- Actual auxiliary-to-reference ratio tends to μ even at a fixed
physical translation of the matched threshold. -/
theorem R44_actual_aux_ratio_sequence (a q : ℕ→ℝ) (μ u : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ)) (hq : Tendsto q atTop (𝓝 0))
    (hGate : ∀ᶠ n : ℕ in atTop, 0≤a n ∧ a n≤3 ∧ 0 < q n ∧ q n≤1/12 ∧ |(1+q n)*a n|≤3) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let r := (t:ℝ)*saddleMean (a n) (-q n)
      R36_actualPairFullDensity (a n) (n+15) (r+u)/R41_referenceDensity (a n) t (r+u)) atTop (𝓝 μ) := by
  let f (n : ℕ) :=
    let t : ℕ := n+18
    let r := (t:ℝ)*saddleMean (a n) (-q n)
    R36_actualPairFullDensity (a n) (n+15) (r+u)/R41_referenceDensity (a n) t (r+u)
  let v := fun n : ℕ => tiltedVariance (a n) (-q n)
  have hv : Tendsto v atTop (𝓝 μ) :=
    R44_actual_tilted_variance_limit a (fun n => -q n) μ hμ ha (by simpa only [neg_zero] using hq.neg)
  obtain ⟨B,hB,n₀,HB⟩ := R44_actual_aux_ratio_at_fixed_shifts |u| (abs_nonneg u)
  have hS : Tendsto (fun n : ℕ => Real.sqrt ((n+16:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 16))
  have hBd : Tendsto (fun n : ℕ => B/Real.sqrt ((n+16:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have hu := tendsto_iff_dist_tendsto_zero.1 hv
  have H := hBd.add hu
  rw [zero_add] at H
  apply tendsto_iff_dist_tendsto_zero.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  · filter_upwards [eventually_ge_atTop n₀,hGate] with n hn hh
    have A := HB (a n) (q n) u n hn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 le_rfl
    change dist (f n) μ ≤ B/Real.sqrt ((n+16:ℕ):ℝ)+dist (v n) μ
    have B' := dist_triangle (f n) (v n) μ
    have C : dist (f n) (v n)≤B/Real.sqrt ((n+16:ℕ):ℝ) := by rw [Real.dist_eq]; exact A
    exact B'.trans (add_le_add C (le_rfl : dist (v n) μ≤dist (v n) μ))

#print axioms R44_eventual_negative_matched_saddle
#print axioms R44_actual_tilted_variance_limit
#print axioms R44_actual_aux_ratio_sequence
end StrongMaximalEndpoint
