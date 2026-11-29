import StrongMaximal.ChangedActionTiltTerminalTower

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_terminalMass_pos {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) : 0 < terminalTiltMoment N 0 θ := by
  rw [terminalTiltMass_exact N h0 h1]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  positivity

theorem R41_terminalMoment_scaled {N : ℕ} (hN : 0 < N) (k : ℕ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ 1/2) :
    θ^k*terminalTiltMoment N k θ ≤ ((k+1).factorial:ℝ)*terminalTiltMoment N 0 θ := by
  have hp := R41_terminalMass_pos hN h0 (by linarith : θ < 1)
  have H := (div_le_iff₀ hp).mp (terminalTiltMoment_normalized_le hN k h0 h1)
  have T := mul_le_mul_of_nonneg_left H (pow_nonneg h0.le k)
  have he : θ^k * (((k+1).factorial:ℝ)*θ⁻¹^k*terminalTiltMoment N 0 θ) =
      ((k+1).factorial:ℝ)*terminalTiltMoment N 0 θ := by
    rw [inv_pow]
    field_simp
  exact T.trans_eq he

theorem R41_terminalMoment_polynomial_scaled {N : ℕ} (hN : 0 < N) {p j : ℕ}
    (hp : p ≤ j) (hj : j ≤ 3) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1/2) :
    θ^(j+2)*(terminalTiltMoment N (p+1) θ+terminalTiltMoment N (p+2) θ) ≤
      1440*terminalTiltMoment N 0 θ := by
  have hf (k : ℕ) (hk : k ≤ p+2) : θ^(j+2)*terminalTiltMoment N k θ ≤
      720*terminalTiltMoment N 0 θ := by
    have hkp : k ≤ 5 := by omega
    have hfact : ((k+1).factorial:ℝ) ≤ 720 := by interval_cases k <;> norm_num
    have hm : 0 ≤ terminalTiltMoment N k θ := by
      apply integral_nonneg
      intro u
      exact mul_nonneg (pow_nonneg (abs_nonneg _) _) (R41_terminalW_nonneg N θ u)
    calc
      _ ≤ θ^k*terminalTiltMoment N k θ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one h0.le (by linarith) (by omega)) hm
      _ ≤ ((k+1).factorial:ℝ)*terminalTiltMoment N 0 θ := R41_terminalMoment_scaled hN k h0 h1
      _ ≤ _ := mul_le_mul_of_nonneg_right hfact (R41_terminalMass_pos hN h0 (by linarith)).le
  rw [mul_add]
  linarith only [hf (p+1) (by omega),hf (p+2) le_rfl]

theorem R41_momentTower_norm {J : ℕ→ℕ→ℝ→ℂ} {θ B : ℝ}
    (hB : 0 ≤ B) (j : ℕ) (hj : j ≤ 3)
    (h : ∀ p i, p ≤ j → i ≤ j → ‖J p i θ‖ ≤ B) :
    ‖R41_momentTower J 0 j θ‖ ≤ 8*B := by
  have hh (p i : ℕ) (hp : p≤j) (hi : i≤j) (c : ℂ) :
      ‖c*J p i θ‖ ≤ ‖c‖*B := by rw [norm_mul]; gcongr; exact h p i hp hi
  interval_cases j
  · exact (h 0 0 le_rfl le_rfl).trans (by linarith)
  · refine (norm_add_le _ _).trans ?_
    dsimp [R41_momentTower]
    linarith only [h 1 0 (by decide) (by decide),h 0 1 (by decide) (by decide),hB]
  · apply (norm_add_le _ _).trans
    dsimp [R41_momentTower]
    have H := norm_add_le (J 2 0 θ) (2*J 1 1 θ)
    have H₂ := hh 1 1 (by decide) (by decide) 2
    have h₂ : ‖(2:ℂ)‖=2 := by norm_num
    rw [h₂] at H₂
    linarith only [H,H₂,h 2 0 (by decide) (by decide),h 0 2 (by decide) (by decide),hB]
  · apply (norm_add_le _ _).trans
    dsimp [R41_momentTower]
    have H := norm_add_le (J 3 0 θ) (3*J 2 1 θ)
    have H' := norm_add_le (J 3 0 θ+3*J 2 1 θ) (3*J 1 2 θ)
    have H₂ := hh 2 1 (by decide) (by decide) 3
    have H₃ := hh 1 2 (by decide) (by decide) 3
    have h₃ : ‖(3:ℂ)‖=3 := by norm_num
    rw [h₃] at H₂ H₃
    linarith only [H,H',H₂,H₃,h 3 0 (by decide) (by decide),h 0 3 (by decide) (by decide)]

/-- Derivatives of the actual finite-terminal correction numerator, with the
finite terminal mass retained to cancel in the quotient. -/
theorem R41_terminalNumerator_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n j : ℕ) (a θ : ℝ),
      0 < N → |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      ‖iteratedDeriv j (R41_terminalNumeratorMoment N a n 0 0) θ‖ ≤
        C*terminalTiltMoment N 0 θ/((n:ℝ)*θ^(j+2)) := by
  obtain ⟨D,hD,hB⟩ := R41_actual_density_normalized_eta_bound
  refine ⟨8*1440*D,by positivity,?_⟩
  intro N n j a θ hN ha h0 h1 hn hj hCut hSkew hErr
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  let B := 1440*(D/n)*terminalTiltMoment N 0 θ/θ^(j+2)
  have hMass := R41_terminalMass_pos hN h0 (by linarith : θ<1)
  have hBp : 0 ≤ B := by unfold B; positivity
  have hJ (p i : ℕ) (hp : p≤j) (hi : i≤j) :
      ‖R41_terminalNumeratorMoment N a n p i θ‖ ≤ B := by
    have hm : AEStronglyMeasurable (R41_actualCorrectionJet a n i θ) volume :=
      ((R41_densityCorrectionAt_jet_continuous a n i θ ha h0 h1 hn
      (hi.trans hj) hCut hSkew hErr).comp continuous_neg).aestronglyMeasurable
    have hb (u : ℝ) : ‖R41_actualCorrectionJet a n i θ u‖ ≤ (D/n)*(|u|+u^2) := by
      unfold R41_actualCorrectionJet R41_densityCorrectionAt
      simpa only [abs_neg,neg_sq,div_mul_eq_mul_div] using hB a θ n i (-u)
        ha h0 h1 hn (hi.trans hj) hCut hSkew hErr
    have H := R41_wJet_integral_budget (N:=N) (p:=p) (j:=i)
      (F:=R41_actualCorrectionJet a n) h0 (by linarith) hm hb
    refine H.trans ?_
    unfold B
    apply (le_div_iff₀ (pow_pos h0 _)).mpr
    have T := mul_le_mul_of_nonneg_left (R41_terminalMoment_polynomial_scaled hN hp hj h0 (by linarith))
      (show 0 ≤ D/(n:ℝ) by positivity)
    nlinarith only [T]
  rw [R41_terminalNumerator_iterated N a θ n j ha h0 h1 hn hj hCut hSkew hErr]
  refine (R41_momentTower_norm hBp j hj hJ).trans_eq ?_
  unfold B
  field_simp
  <;> ring

#print axioms R41_terminalNumerator_bound
end StrongMaximalEndpoint
