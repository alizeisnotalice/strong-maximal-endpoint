import StrongMaximal.TiltedPayoffCenter

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

theorem centeredWeightedPayoff_terminal_mass_floor (a θ : ℝ) {N : ℕ} (hN : 0 < N) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3))
    (hκ : |tiltedSkewness a θ (m+3)| ≤ 1)
    (hb : tiltedZeroBudget a θ m ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (m+3)/2) :
    ENNReal.ofReal (Real.exp (-1)*halfNormalFloor*terminalTiltMoment N 0 θ/
      (8*tiltedStandardDeviation a θ (m+3))) ≤ centeredWeightedPayoff a θ N (m+3) 0 := by
  let s := tiltedStandardDeviation a θ (m+3)
  let T := Icc (θ⁻¹/2) θ⁻¹
  let d := halfNormalFloor/(2*s)
  let K := Real.exp (-1)*(1+θ⁻¹/(2*N))
  let g := fun z : ℝ => ENNReal.ofReal (actualCenteredTiltedDensity a θ (m+2) z)*
    terminalTiltWeight N θ (0-z)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  have hd : 0 ≤ d := div_nonneg halfNormalFloor_pos.le (by positivity)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hK : 0 ≤ K := by unfold K; positivity
  have hθ1 : θ < 1 := by linarith
  have hGI : centeredWeightedPayoff a θ N (m+3) 0 = ∫⁻ z, g z :=
    centeredWeightedPayoff_eq_density a θ N (k:=m+2) (by omega) hθ1 0
  have hpt : ∀ᵐ z ∂((volume:Measure ℝ).restrict T), ENNReal.ofReal (d*K) ≤ g z := by
    have hT : MeasurableSet T := measurableSet_Icc
    filter_upwards [ae_restrict_mem hT] with z hz
    have hzpos : 0 < z := (show 0 < θ⁻¹/2 by positivity).trans_le hz.1
    have hza : |z| ≤ s/2 := by rw [abs_of_pos hzpos]; exact hz.2.trans hwidth
    have hD := actualCenteredTiltedDensity_mid_floor a θ m ha hθ0.le hθ hL hκ hb hza
    have he : Real.exp (-1) ≤ Real.exp (-θ*z) := by
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonneg_left hz.2 hθ0.le
      rw [mul_inv_cancel₀ hθ0.ne'] at H
      linarith
    have hcall : 1+θ⁻¹/(2*N) ≤ 1+z/N := by
      have H := div_le_div_of_nonneg_right hz.1 hN0.le
      rw [div_div] at H
      linarith
    have hP : K ≤ (terminalTiltWeight N θ (-z)).toReal := by
      rw [terminalTilt_negative_real N θ hzpos]
      unfold K
      exact (mul_le_mul he hcall (by positivity) (by positivity)).trans_eq (by ring)
    have hPQ : ENNReal.ofReal K ≤ terminalTiltWeight N θ (-z) :=
      (ENNReal.ofReal_le_ofReal hP).trans ENNReal.ofReal_toReal_le
    rw [ENNReal.ofReal_mul hd]
    unfold g
    rw [zero_sub]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hD) hPQ (by positivity) (by positivity)
  have hr : terminalTiltMoment N 0 θ ≤ 2*θ⁻¹ + θ⁻¹^2/N := by
    rw [terminalTiltMass_exact N hθ0 hθ1]
    have H : 1/(θ*(1-θ)) ≤ 2*θ⁻¹ := by
      apply (div_le_iff₀ (mul_pos hθ0 (by linarith))).2
      rw [show 2*θ⁻¹*(θ*(1-θ))=2*(1-θ) by field_simp [hθ0.ne']]
      linarith
    have HH : 1/(N*θ^2) = θ⁻¹^2/N := by rw [inv_pow]; field_simp [hN0.ne',hθ0.ne']
    linarith
  have hI : (∫⁻ _ : ℝ in T, ENNReal.ofReal (d*K)) = ENNReal.ofReal (d*K*(θ⁻¹/2)) := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
      ← ENNReal.ofReal_mul (mul_nonneg hd hK)]
    rw [show θ⁻¹-θ⁻¹/2=θ⁻¹/2 by ring]
  rw [hGI]
  calc
    _ ≤ ENNReal.ofReal (d*K*(θ⁻¹/2)) := by
      apply ENNReal.ofReal_le_ofReal
      have H := mul_le_mul_of_nonneg_left hr (show 0 ≤ Real.exp (-1)*halfNormalFloor/(8*s) from div_nonneg (mul_nonneg (Real.exp_nonneg _) halfNormalFloor_pos.le) (by positivity))
      refine le_trans (le_of_eq ?_) (H.trans_eq ?_)
      · ring
      · unfold d K
        ring
    _ = ∫⁻ _ : ℝ in T, ENNReal.ofReal (d*K) := hI.symm
    _ ≤ ∫⁻ z in T, g z := lintegral_mono_ae hpt
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

#print axioms centeredWeightedPayoff_terminal_mass_floor

/-- The terminal mass cancels from the true normalized derivative bound.
The constant is uniform over all N≥1, including small Nθ. -/
theorem normalizedTiltedPayoff_uniform_spatial_bounds (a θ : ℝ) {N : ℕ}
    (hN : 0 < N) (p n : ℕ) (hn : n+2 ≤ p+3)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (p+4))
    (hκ : |tiltedSkewness a θ (p+4)| ≤ 1)
    (hb : tiltedZeroBudget a θ (p+1) ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (p+4)/2) :
    let s := tiltedStandardDeviation a θ (p+3)
    let den := Real.exp (-1)*halfNormalFloor
    ContDiff ℝ n (normalizedTiltedPayoff a θ N (p+3)) ∧
      ∀ j ≤ n, ∀ x, |iteratedDeriv j (normalizedTiltedPayoff a θ N (p+3)) x| ≤
          (8*tiltedStandardDeviation a θ (p+4)/den)*
          (actualTiltedOrderBudget a θ (p+3-(j+2)) j/(2*Real.pi*s^(j+1))) := by
  let s := tiltedStandardDeviation a θ (p+3)
  let s' := tiltedStandardDeviation a θ (p+4)
  let D := Real.exp (-1)*halfNormalFloor
  let M := terminalTiltMoment N 0 θ
  let B := fun j : ℕ => actualTiltedOrderBudget a θ (p+3-(j+2)) j/(2*Real.pi*s^(j+1))
  have hθ1 : θ < 1 := by linarith
  have hs' : 0 < s' := tiltedStandardDeviation_pos a θ (by omega) hθ1
  have hD : 0 < D := mul_pos (Real.exp_pos _) halfNormalFloor_pos
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hM : 0 < M := by unfold M; rw [terminalTiltMass_exact N hθ0 hθ1]; positivity
  have hFloor : ENNReal.ofReal (D*M/(8*s')) ≤ centeredWeightedPayoff a θ N ((p+2)+2) 0 := by
    simpa only [D,M,s',Nat.add_assoc, show 1+3=4 by decide] using
      centeredWeightedPayoff_terminal_mass_floor a θ hN (p+1) ha hθ0 hθ hL hκ hb hwidth
  have hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) x| ≤ B j := by
    intro j hj
    exact (actualCenteredTiltedDensity_higher_bound a θ p j (by omega) ha hθ0.le hθ).2
  have hS := (actualCenteredTiltedDensity_higher_bound a θ p n hn ha hθ0.le hθ).1
  refine ⟨(normalizedTiltedPayoff_spatial_deriv a θ N (by omega) hθ0 hθ1 n hS B hB).1,?_⟩
  intro j hj x
  have h := normalizedTiltedPayoff_spatial_deriv_le a θ hN (by omega) hθ0 hθ1 n hS B hB
    (show 0 < D*M/(8*s') by positivity) hFloor j hj x
  rw [← terminalTiltMass_exact N hθ0 hθ1] at h
  refine h.trans_eq ?_
  change M*B j/(D*M/(8*s')) = 8*s'/D*(B j)
  field_simp [hs'.ne',hD.ne',hM.ne']

theorem normalizedTiltedPayoff_uniform_fourth_remainder (a θ : ℝ) {N : ℕ}
    (hN : 0 < N) (p : ℕ) (hn : 6 ≤ p+3)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (p+4))
    (hκ : |tiltedSkewness a θ (p+4)| ≤ 1)
    (hb : tiltedZeroBudget a θ (p+1) ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (p+4)/2) :
    let t := p+3
    let H := normalizedTiltedPayoff a θ N t
    let s := tiltedStandardDeviation a θ t
    let C := (8*tiltedStandardDeviation a θ (p+4)/(Real.exp (-1)*halfNormalFloor))*
      (actualTiltedOrderBudget a θ (t-6) 4/(2*Real.pi*s^5))
    ∀ x, |tiltedPayoffThirdRemainder a θ N t
        (iteratedDeriv 1 H 0) (iteratedDeriv 2 H 0) (iteratedDeriv 3 H 0) x| ≤ C*|x|^4/24 := by
  dsimp only
  obtain ⟨hS,hB⟩ := normalizedTiltedPayoff_uniform_spatial_bounds a θ hN p 4 hn ha hθ0 hθ hL hκ hb hwidth
  exact uniform_cubic_taylor_remainder hS _ (hB 4 le_rfl)

#print axioms normalizedTiltedPayoff_uniform_spatial_bounds
#print axioms normalizedTiltedPayoff_uniform_fourth_remainder
end StrongMaximalEndpoint
