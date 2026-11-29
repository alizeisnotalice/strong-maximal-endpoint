import StrongMaximal.ChangedActionPoissonAuxIntegral

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R36_spatial_freq_norm (k : ℕ) (hk : k ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ),
      |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → 0 < n → j ≤ 3 →
      (∫ u : ℝ, |u|^k * ‖iteratedDeriv j
        (fun η => (R41_trueCenteredFactor a η u)^(n+14)) θ‖) ≤ C/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨L,hL,hLo⟩ := R41_actual_power_lowFreq_integral k
  obtain ⟨H,hH,hHi⟩ := R41_highFreq_integral_n14
  refine ⟨L+H,add_nonneg hL hH,?_⟩
  intro a θ n j ha h0 h1 hn hj
  let F := R41_fourierJetKernel a (n+14) k j 0 θ
  let S := Icc (-1:ℝ) 1
  have hF := (R41_fourierJet_integrable a (n+14) k j 0 θ (by omega) hj ha h0 h1).norm
  have hcomp : Sᶜ = {u : ℝ | 1 < |u|} := by
    ext u
    change ¬ ((-1:ℝ) ≤ u ∧ u ≤ 1) ↔ 1 < |u|
    rw [← abs_le]
    exact not_le
  have hnorm (u : ℝ) : ‖F u‖ = _ := R41_fourierJet_norm a (n+14) k j 0 θ u
  have hLo' := hLo a θ (n+10) j ha h0 h1 (by omega) hj
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnle : (n:ℝ) ≤ ((n+10:ℕ):ℝ) := by push_cast; linarith
  have hs1 : 1 ≤ Real.sqrt (n:ℝ) :=
    (Real.le_sqrt (by norm_num) hn0.le).2 (by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have hfL : (∫ u in S, ‖F u‖) ≤ L/(Real.sqrt (n:ℝ))^(k+1) := by
    unfold S
    simp_rw [hnorm]
    refine hLo'.trans ?_
    apply div_le_div_of_nonneg_left hL (by positivity)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnle) _
  have hfH := (hHi a θ n k j 0 ha h0 h1 hn (by omega) hj).trans
    (R41_nn_time_sqrt_div_comparison hn hH (p:=k+1) (by omega))
  simp_rw [← hnorm]
  rw [← integral_add_compl (s:=S) measurableSet_Icc hF, hcomp,add_div]
  exact add_le_add hfL hfH

#print axioms R36_spatial_freq_norm
end StrongMaximalEndpoint
