import StrongMaximal.ChangedActionR44MatchedMomentScales

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- Quantitative lower tilt size on the actual matched profile. -/
theorem R44_selected_tilt_scale_lower (q : ℕ→ℝ) (μ C : ℝ) (hm : 0<μ)
    (hQ : ∀ᶠ n : ℕ in atTop, R44_exactMatchedDistance μ C (n+18)/15 ≤ q n) :
    ∀ᶠ n : ℕ in atTop, (μ/900)*R44_logScale (n+18)  ≤  (q n)^2 := by
  let N := fun n : ℕ => n+18
  let x := fun n : ℕ => R44_exactMatchedDistance μ C (N n)
  let v := fun n : ℕ => R44_rootScale (N n)
  let m := Real.sqrt μ
  have hp : 0 < m := Real.sqrt_pos.2 hm
  have ht : Tendsto N atTop atTop := tendsto_add_atTop_nat 18
  have HX : Tendsto (fun n => x n/v n) atTop (𝓝 m) := (R44_matched_distance_scale μ C hm).1.comp ht
  have hx := HX.eventually_const_lt (show m/2 < m by linarith only [hp])
  filter_upwards [hx,hQ] with n hl hq
  have hN : 1<N n := by unfold N; omega
  have hv : 0<v n := R44_rootScale_pos hN
  have A : m/2*v n ≤ x n := ((lt_div_iff₀ hv).1 hl).le
  have H : m/30*v n ≤ q n := by
    change x n/15 ≤ q n at hq
    linarith only [A,hq]
  have J := pow_le_pow_left₀ (show 0 ≤ m/30*v n by positivity) H 2
  rw [mul_pow,div_pow,show m^2=μ from Real.sq_sqrt hm.le] at J
  have e : (v n)^2=R44_logScale (N n) := R44_rootScale_sq hN
  rw [e] at J
  norm_num at J
  exact J

#print axioms R44_selected_tilt_scale_lower
end StrongMaximalEndpoint
