import StrongMaximal.ChangedActionR43Initialization
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem R44_harmonic_eq (n : ℕ) : R36_harmonic n = (harmonic n:ℝ) := by
  unfold R36_harmonic harmonic
  push_cast
  simp only [one_div]

theorem R44_harmonic_ratio :
    Tendsto (fun n : ℕ => (R36_harmonic n-1)/Real.log (n:ℝ)) atTop (𝓝 1) := by
  have hA : Tendsto (fun n : ℕ => R36_harmonic n-Real.log (n:ℝ)-1) atTop
      (𝓝 (Real.eulerMascheroniConstant-1)) := by
    simp only [R44_harmonic_eq]
    exact Real.tendsto_harmonic_sub_log.sub_const 1
  have hB : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H := tendsto_const_nhds.add (hA.div_atTop hB) (a:= (1:ℝ))
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hN : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hL : 0<Real.log (n:ℝ) := Real.log_pos hN
  field_simp [hL.ne']
  <;> ring

theorem R44_poisson_exact_at_match {a : ℝ} (ha : 0≤a) (ℓ : ℝ) (n : ℕ) :
    let t : ℕ := n+3
    let r := (t:ℝ)*ℓ
    R41_poisson a ℓ t r =
      (actionP a/8)*(R36_actualPairFullDensity a n r*(R36_harmonic t-1)) := by
  intro t r
  rw [R36_poisson_closed_pointwise ha ℓ n r]
  have he : r/(t:ℝ)=ℓ := by unfold r; field_simp [show (t:ℝ)≠0 by unfold t; positivity]
  unfold R36_closedPoisson
  change _*((t:ℝ)*(R41_referenceDensity a t r*(r/(t:ℝ)-ℓ)^2)+_) = _
  rw [he]
  ring

/-- Transfer the only density-ratio limit needed at the exact matched
point. This theorem does not assume a fixed-shift derivative estimate. -/
theorem R44_poisson_matched_limit (a ℓ : ℕ→ℝ) {μ : ℝ}
    (ha : ∀ n, 0≤a n) (hμ : μ=1+Real.exp (-μ))
    (hAction : Tendsto (fun n => actionP (a n)) atTop (𝓝 (actionP μ)))
    (hRatio : Tendsto (fun n =>
      let t : ℕ := n+3
      let r := (t:ℝ)*ℓ n
      R36_actualPairFullDensity (a n) n r/R41_referenceDensity (a n) t r)
      atTop (𝓝 μ)) :
    Tendsto (fun n =>
      let t : ℕ := n+3
      let r := (t:ℝ)*ℓ n
      R41_poisson (a n) (ℓ n) t r/
        (R41_referenceDensity (a n) t r*Real.log (t:ℝ))) atTop (𝓝 ((μ-1)/8)) := by
  have hH := R44_harmonic_ratio.comp (tendsto_add_atTop_nat 3)
  have hA := hAction.div_const 8
  have hc : actionP μ/8*μ*1=(μ-1)/8 := by
    rw [actionP_mu hμ]
    have hm : μ≠0 := by linarith [Real.exp_pos (-μ)]
    field_simp
  have HT := (hA.mul hRatio).mul hH
  rw [hc] at HT
  refine HT.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  rw [R44_poisson_exact_at_match (ha n) (ℓ n) n]
  rw [← div_div]; simp only [div_eq_mul_inv]
  ring

#print axioms R44_harmonic_ratio
#print axioms R44_poisson_exact_at_match
#print axioms R44_poisson_matched_limit
end StrongMaximalEndpoint
