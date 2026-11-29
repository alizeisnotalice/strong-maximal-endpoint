import StrongMaximal.ChangedActionR44FiniteInnerBranch
import StrongMaximal.ChangedActionR44RatioLimit

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

structure R44SelectedMatchedData (μ α C Λ : ℝ) (s : ℕ→ℝ) (t₀ N : ℕ) (a q : ℝ) : Prop where
  one_le_action : 1 ≤ a
  action_le_mu : a ≤ μ
  close_action : |a-μ| ≤ R44_exactMatchedDistance μ C N
  positive_tilt_size : 0 < q
  small_tilt_size : q ≤ 1/12
  product_gate : |(1+q)*a| ≤ 3
  exact_match : matchedEll a = μ-R44_exactMatchedDistance μ C N
  saddle : matchedEll a = saddleMean a (-q)
  drift_lower : R44_exactMatchedDistance μ C N / 3 ≤ actionMean a-a
  drift_upper : actionMean a-a ≤ R44_exactMatchedDistance μ C N / 2
  tilt_lower : (actionMean a-a)/5 ≤ q
  tilt_upper : q ≤ 4*(actionMean a-a)
  drift_budget : (actionMean a-a)^2 ≤ μ*Real.log (N:ℝ)/(N:ℝ)
  upper : adaptiveU N ((N:ℝ)*matchedEll a) ≤
    R43_innerPayoff a (matchedEll a) α (Λ*(actionMean a-a)^2/(N:ℝ)) s N N
      ((N:ℝ)*matchedEll a-4*(t₀:ℝ))

set_option maxHeartbeats 6200000 in
/-- Choose a single actual matched profile and its genuine negative tilt
for every large horizon, preserving the finite inner bound. -/
theorem R44_selected_matched_profiles (μ α C : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hα : 1<α) :
    ∃ Λ : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ, ∃ a q : ℕ→ℝ,
      0≤Λ ∧ Monotone s ∧ (∀ t : ℕ, 0 ≤ s t ∧ s t ≤ 1) ∧
      Tendsto a atTop (𝓝 μ) ∧ Tendsto q atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, R44SelectedMatchedData μ α C Λ s t₀ (n+18) (a n) (q n)) := by
  classical
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₀ : 0<μ := zero_lt_one.trans hμ₁
  have hμ₂ : μ≤2 := by
    have H := Real.exp_le_one_iff.mpr (by linarith only [hμ₁] : -μ≤0)
    linarith only [H,hμ]
  obtain ⟨Λ,s,t₀,hΛ,hMon,hs,HW⟩ := R44_finite_inner_branch_at_threshold μ α C hμ hα
  let x := R44_exactMatchedDistance μ C
  have hx : Tendsto x atTop (𝓝 0) := (R44_matched_distance_scale μ C hμ₀).2
  have Eg : ∀ᶠ N : ℕ in atTop, ∃ a q : ℝ, R44SelectedMatchedData μ α C Λ s t₀ N a q := by
    filter_upwards [HW,hx.eventually_lt_const (show (0:ℝ)<1/96 by norm_num)] with N hA hSmall
    obtain ⟨a,ha₁,haμ,he,hAx,hx₀,hb₁,hb₂,hbB,hUp⟩ := hA
    have ha₀ : 0≤a := zero_le_one.trans ha₁
    have ha₂ : a≤2 := haμ.trans hμ₂
    have hb : 0<actionMean a-a := by linarith only [hx₀,hb₁]
    have hb' : 2*(actionMean a-a)≤1/96 := by
      change R44_exactMatchedDistance μ C N < 1/96 at hSmall
      linarith only [hSmall,hb₂]
    obtain ⟨q,hq,hqLo,hqHi,hqSm,hQa,hSa⟩ := R44_eventual_negative_matched_saddle a ha₀ ha₂ hb hb'
    exact ⟨a,q,ha₁,haμ,hAx,hq,hqSm,hQa,he,hSa,hb₁,hb₂,hqLo,hqHi,hbB,hUp⟩
  have hd := tendsto_add_atTop_nat 18
  obtain ⟨n₀,H⟩ := eventually_atTop.mp (hd.eventually Eg)
  have hChoice (n : ℕ) : ∃ a q : ℝ, n₀≤n → R44SelectedMatchedData μ α C Λ s t₀ (n+18) a q := by
    by_cases h : n₀≤n
    · obtain ⟨a,q,hAQ⟩ := H n h
      exact ⟨a,q,fun _ => hAQ⟩
    · exact ⟨μ,0,fun hh => (h hh).elim⟩
  choose a q Hprofit using hChoice
  have hprof : ∀ᶠ n : ℕ in atTop, R44SelectedMatchedData μ α C Λ s t₀ (n+18) (a n) (q n) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn using Hprofit n hn
  have hx' : Tendsto (fun n : ℕ => x (n+18)) atTop (𝓝 0) := hx.comp hd
  have ha : Tendsto a atTop (𝓝 μ) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx'
    · exact Eventually.of_forall (fun _ => dist_nonneg)
    · filter_upwards [hprof] with n hn
      rw [Real.dist_eq]
      exact hn.close_action
  have hq : Tendsto q atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2*x (n+18)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul hx'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    · exact hprof.mono (fun _ H => H.positive_tilt_size.le)
    · filter_upwards [hprof] with n hn
      have hc := hn.tilt_upper
      have hb := hn.drift_upper
      change q n≤2*R44_exactMatchedDistance μ C (n+18)
      linarith only [hc,hb]
  exact ⟨Λ,s,t₀,a,q,hΛ,hMon,hs,ha,hq,hprof⟩

#print axioms R44_selected_matched_profiles
end StrongMaximalEndpoint
