import StrongMaximal.ChangedActionTiltFourierSlope

namespace StrongMaximalEndpoint
open Set MeasureTheory Complex

theorem R41_integral_low_outer {F : ℝ→ℂ} (hF : Integrable F) {L H : ℝ}
    (hl : ‖∫ u in Icc (-1:ℝ) 1, F u‖ ≤ L)
    (hh : (∫ u in {u : ℝ | 1 < |u|}, ‖F u‖) ≤ H) :
    ‖∫ u : ℝ, F u‖ ≤ L+H := by
  let S := Icc (-1:ℝ) 1
  have hs : Sᶜ = {u : ℝ | 1 < |u|} := by
    ext u
    change ¬ ((-1:ℝ) ≤ u ∧ u ≤ 1) ↔ 1 < |u|
    rw [← abs_le]
    exact not_le
  rw [← integral_add_compl (s:=S) measurableSet_Icc hF,hs]
  exact (norm_add_le _ _).trans (add_le_add hl ((norm_integral_le_integral_norm _).trans hh))

theorem R41_nn_time_sqrt_div_comparison {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0 ≤ C)
    {p : ℕ} (hp : p ≤ 4) :
    C/(n:ℝ)^2 ≤ C/(Real.sqrt (n:ℝ))^p := by
  let s := Real.sqrt (n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.mpr hn0
  have hs1 : 1 ≤ s := (Real.le_sqrt (by norm_num) hn0.le).2 (by simpa)
  have hsp : s^p  ≤  s^4 := pow_le_pow_right₀ hs1 hp
  have he : s^4 = (n:ℝ)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hn0.le]
  change C/(n:ℝ)^2 ≤ C/s^p
  rw [← he]
  exact div_le_div_of_nonneg_left hC (pow_pos hs _) hsp

/-- Whole-line absolute spatial-frequency bounds, including uniform tilt
derivatives of orders zero through three, for the actual density kernels. -/
theorem R41_whole_centeredFourierJet_direct (k : ℕ) (hk : k ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ) (x : ℝ),
      |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → 0<n → j ≤ 3 →
      ‖R41_centeredFourierJet a (n+14) k j x θ‖  ≤  C/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨L,hL,hLow⟩ := R41_actual_power_lowFreq_integral k
  obtain ⟨H,hH,hHigh⟩ := R41_highFreq_integral_n14
  let Z := (2*Real.pi)⁻¹
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z*(L+H),by positivity,?_⟩
  intro a θ n j x ha h0 h1 hn hj
  let F := R41_fourierJetKernel a (n+14) k j x θ
  have hF : Integrable F := R41_fourierJet_integrable a (n+14) k j x θ (by omega) hj ha h0 h1
  have hh := hHigh a θ n k j x ha h0 h1 hn hk hj
  have hhl := R41_nn_time_sqrt_div_comparison hn hH (show k+1 ≤ 4 by omega)
  have hl := hLow a θ (n+10) j ha h0 h1 (by omega) hj
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hnle : (n:ℝ) ≤ ((n+10:ℕ):ℝ) := by push_cast; linarith
  have hsq : (Real.sqrt (n:ℝ))^(k+1) ≤ (Real.sqrt ((n+10:ℕ):ℝ))^(k+1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnle) _
  have hl' : ‖∫ u in Icc (-1:ℝ) 1, F u‖ ≤ L/(Real.sqrt (n:ℝ))^(k+1) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have he (u : ℝ) : ‖F u‖=|u|^k*‖iteratedDeriv j
        (fun η => (R41_trueCenteredFactor a η u)^(n+10+4)) θ‖ :=
      R41_fourierJet_norm a (n+14) k j x θ u
    simp_rw [he]
    exact hl.trans (div_le_div_of_nonneg_left hL (pow_pos (Real.sqrt_pos.mpr hn0) _) hsq)
  have h := R41_integral_low_outer hF hl' (hh.trans hhl)
  unfold R41_centeredFourierJet
  rw [norm_smul,Real.norm_of_nonneg hZ]
  exact (mul_le_mul_of_nonneg_left h hZ).trans_eq (by ring)

theorem R41_whole_centeredFourierJet_slope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ), |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → 0<n → j ≤ 3 →
      ‖R41_centeredFourierJet a (n+14) 1 j 0 θ‖  ≤  C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨L,hL,hLow⟩ := R41_low_center_slope_norm
  obtain ⟨H,hH,hHigh⟩ := R41_highFreq_integral_n14
  let Z := (2*Real.pi)⁻¹
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z*(L+H),by positivity,?_⟩
  intro a θ n j ha h0 h1 hn hj
  let F := R41_fourierJetKernel a (n+14) 1 j 0 θ
  have hF : Integrable F := R41_fourierJet_integrable a (n+14) 1 j 0 θ (by omega) hj ha h0 h1
  have hh := hHigh a θ n 1 j 0 ha h0 h1 hn (by decide) hj
  have hhl := R41_nn_time_sqrt_div_comparison hn hH (show (3:ℕ) ≤ 4 by decide)
  have hl := hLow a θ (n+10) j ha h0 h1 (by omega) hj
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hnle : (n:ℝ) ≤ ((n+10:ℕ):ℝ) := by push_cast; linarith
  have hsq : (Real.sqrt (n:ℝ))^3 ≤ (Real.sqrt ((n+10:ℕ):ℝ))^3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnle) _
  have hl' : ‖∫ u in Icc (-1:ℝ) 1, F u‖ ≤ L/(Real.sqrt (n:ℝ))^3 :=
    hl.trans (div_le_div_of_nonneg_left hL (pow_pos (Real.sqrt_pos.mpr hn0) _) hsq)
  have h := R41_integral_low_outer hF hl' (hh.trans hhl)
  unfold R41_centeredFourierJet
  rw [norm_smul,Real.norm_of_nonneg hZ]
  exact (mul_le_mul_of_nonneg_left h hZ).trans_eq (by ring)

/-- True mixed derivatives of the physical density, not merely a
bound on a spectral proxy. -/
theorem R41_actualCenteredDensity_mixed_direct_bound (k : ℕ) (hk : k ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ) (x : ℝ),
      |a| ≤ 3 → 0<θ → θ<1/12 → 0<n → j ≤ 3 →
      ‖iteratedDeriv j (fun η => iteratedDeriv k
        (fun y => (actualCenteredTiltedDensity a η (n+13) y:ℂ)) x) θ‖ ≤
        C/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨C,hC,h⟩ := R41_whole_centeredFourierJet_direct k hk
  refine ⟨C,hC,?_⟩
  intro a θ n j x ha h0 h1 hn hj
  rw [R41_actualCenteredDensity_fourier_mixed a θ k j (by omega) hj ha h0 h1 x]
  exact h a θ n j x ha h0.le h1.le hn hj

theorem R41_actualCenteredDensity_mixed_center_slope_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ),
      |a| ≤ 3 → 0<θ → θ<1/12 → 0<n → j ≤ 3 →
      ‖iteratedDeriv j (fun η => iteratedDeriv 1
        (fun y => (actualCenteredTiltedDensity a η (n+13) y:ℂ)) 0) θ‖ ≤
        C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨C,hC,h⟩ := R41_whole_centeredFourierJet_slope
  refine ⟨C,hC,?_⟩
  intro a θ n j ha h0 h1 hn hj
  rw [R41_actualCenteredDensity_fourier_mixed a θ 1 j (by omega) hj ha h0 h1 0]
  exact h a θ n j ha h0.le h1.le hn hj

#print axioms R41_actualCenteredDensity_mixed_direct_bound
#print axioms R41_actualCenteredDensity_mixed_center_slope_bound
#print axioms R41_whole_centeredFourierJet_direct
#print axioms R41_whole_centeredFourierJet_slope
end StrongMaximalEndpoint
