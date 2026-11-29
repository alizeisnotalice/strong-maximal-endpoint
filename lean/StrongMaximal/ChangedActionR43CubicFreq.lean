import StrongMaximal.ChangedActionR36SpatialFreq

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R43_highFreq_integral_n14_cubic :
    ∃ A : ℝ, 0≤A ∧ ∀ (a θ : ℝ) (n k j : ℕ) (x : ℝ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n → k≤3 → j≤3 →
      (∫ u in {u : ℝ | 1 < |u|}, ‖R41_fourierJetKernel a (n+14) k j x θ u‖) ≤
        A/(n:ℝ)^2 := by
  obtain ⟨C,hC,hB⟩ := R41_actual_power_outer_weighted
  let D := {u : ℝ | 1 < |u|}
  let I := ∫ x, R41_outerInvSquare x
  have hI : 0≤I := integral_nonneg R41_outerInvSquare_nonneg
  have hC0 : 0≤C := by linarith
  let B := 5*(1+120*C)^3*((5:ℕ).factorial:ℝ)/(Real.log (Real.sqrt 2))^5
  have hd : 0<Real.log (Real.sqrt 2) := Real.log_pos ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  have hB0 : 0≤B := by unfold B; positivity
  refine ⟨2*B*I, by positivity,?_⟩
  intro a θ n k j x ha h0 h1 hn hk hj
  let r := n+2-k
  have he : (r+k+8)+4=n+14 := by unfold r; omega
  have hr : n≤r+1 := by unfold r; omega
  have hD : MeasurableSet D :=
    measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ=>|x|))
  have hF := (R41_fourierJet_integrable a (n+14) k j x θ (by omega) hj ha h0 h1).norm
  let σ := 1/Real.sqrt 2
  have hσ0 : 0≤σ := by unfold σ; positivity
  have hσ1 : σ≤1 := by
    unfold σ
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hhalf : 1/2≤ σ := by
    unfold σ
    rw [le_div_iff₀ (by positivity)]
    have hs : Real.sqrt 2≤2 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [hs]
  have hpow : σ^r≤2*σ^n := by
    have h₁ := pow_le_pow_of_le_one hσ0 hσ1 hr
    rw [pow_succ] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hhalf (pow_nonneg hσ0 r)
    linarith only [h₁,h₂]
  have htail : R41_powerTailConstant C (n+14) r ≤ 2*R41_powerTailConstant C (n+14) n := by
    unfold R41_powerTailConstant
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  let A := 2*R41_powerTailConstant C (n+14) n
  have hpt (u : ℝ) (hu : u∈D) : ‖R41_fourierJetKernel a (n+14) k j x θ u‖ ≤ A*R41_outerInvSquare u := by
    have hu' : 1 < |u| := hu
    rw [R41_fourierJet_norm]
    have h := hB a θ u r k j ha h0 h1 hu'.le hj
    dsimp only at h
    rw [he] at h
    change _ ≤ A*R41_outerInvSquare u
    unfold R41_outerInvSquare
    rw [indicator_of_mem hu]
    exact h.trans (mul_le_mul_of_nonneg_right htail (by positivity))
  calc
    _ ≤ ∫ u in D, A*R41_outerInvSquare u :=
      setIntegral_mono_on hF.integrableOn (R41_outerInvSquare_integrable.const_mul _).integrableOn hD hpt
    _ ≤ ∫ u, A*R41_outerInvSquare u :=
      setIntegral_le_integral (R41_outerInvSquare_integrable.const_mul _)
        (Eventually.of_forall (fun u => mul_nonneg (by unfold A R41_powerTailConstant; positivity)
          (R41_outerInvSquare_nonneg u)))
    _ ≤ _ := by
      rw [integral_const_mul]
      change (2*R41_powerTailConstant C (n+14) n)*I ≤ (2*B)*I/(n:ℝ)^2
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (R41_powerTailConstant_n14 hC0 hn) (by norm_num : (0:ℝ)≤2)) hI).trans_eq (by ring)

#print axioms R43_highFreq_integral_n14_cubic

theorem R43_spatial_freq_norm_cubic (k : ℕ) (hk : k ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ),
      |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → 0 < n → j ≤ 3 →
      (∫ u : ℝ, |u|^k * ‖iteratedDeriv j
        (fun η => (R41_trueCenteredFactor a η u)^(n+14)) θ‖) ≤ C/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨L,hL,hLo⟩ := R41_actual_power_lowFreq_integral k
  obtain ⟨H,hH,hHi⟩ := R43_highFreq_integral_n14_cubic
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

#print axioms R43_spatial_freq_norm_cubic
end StrongMaximalEndpoint
