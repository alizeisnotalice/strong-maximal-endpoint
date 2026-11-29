import StrongMaximal.ChangedActionTiltTerminalProduct

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_productTower_scaled_norm {I J : ℕ→ℝ→ℂ} {θ L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (j : ℕ) (hj : j ≤ 3)
    (h : ∀ i p, i+p=j → L*‖I i θ*J p θ‖ ≤ B) :
    L*‖R41_productTower I J j θ‖ ≤ 8*B := by
  let K := fun (i p : ℕ) (θ : ℝ) => if i+p=j then (L:ℂ)*(I i θ*J p θ) else 0
  have H := R41_momentTower_norm (J:=K) (θ:=θ) hB j hj (fun i p _ _ => by
    unfold K
    by_cases h' : i+p=j
    · rw [if_pos h',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
      exact h i p h'
    · simpa [h'] using hB)
  have he : R41_momentTower K 0 j θ = (L:ℂ)*R41_productTower I J j θ := by
    dsimp only [K]
    interval_cases j <;> norm_num [R41_momentTower,R41_productTower,Pi.mul_apply] <;> ring
  simpa only [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL] using H

/-- Uniform relative jet budget for the genuine finite-terminal Mills correction. -/
theorem R41_finiteTerminalDelta_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n j : ℕ) (a θ : ℝ),
      0 < N → |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      ‖iteratedDeriv j (R41_finiteTerminalDelta N a n) θ‖ ≤ C/((n:ℝ)*θ^(j+2)) := by
  obtain ⟨D,hD,hB⟩ := R41_terminalNumerator_bound
  refine ⟨192*D,by positivity,?_⟩
  intro N n j a θ hN ha h0 h1 hn hj hCut hSkew hErr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let I := fun i η => (R41_massInverseJet N i η:ℂ)
  let J := R41_momentTower (R41_terminalNumeratorMoment N a n) 0
  let M := terminalTiltMoment N 0 θ
  have hM : 0 < M := R41_terminalMass_pos hN h0 (by linarith)
  have hA (i p : ℕ) (hip : i+p=j) : θ^(j+2)*‖I i θ * J p θ‖ ≤ 24*D/(n:ℝ) := by
    have hi := R41_massInverseJet_bound N hN h0 (by linarith) i (by omega)
    have hp := hB N n p a θ hN ha h0 h1 hn (by omega) hCut hSkew hErr
    rw [R41_terminalNumerator_iterated N a θ n p ha h0 h1 hn (by omega) hCut hSkew hErr] at hp
    change ‖J p θ‖ ≤ D*M/((n:ℝ)*θ^(p+2)) at hp
    have H := mul_le_mul hi hp (norm_nonneg _) (by positivity : 0 ≤ 24*M⁻¹)
    change θ^i*‖I i θ‖*‖J p θ‖ ≤ 24*M⁻¹*(D*M/((n:ℝ)*θ^(p+2))) at H
    have hpow : 0 < θ^(p+2) := pow_pos h0 _
    have HH := mul_le_mul_of_nonneg_right H hpow.le
    rw [norm_mul,show j+2=i+(p+2) by omega,pow_add]
    refine le_trans (le_of_eq ?_) (HH.trans_eq ?_)
    · ring
    · field_simp
      <;> ring
  have H := R41_productTower_scaled_norm (I:=I) (J:=J) (pow_nonneg h0.le _)
    (show 0 ≤ 24*D/(n:ℝ) by positivity) j hj hA
  rw [R41_finiteTerminalDelta_iterated N a θ n j hN ha h0 h1 hn hj hCut hSkew hErr]
  apply (le_div_iff₀ (mul_pos hn' (pow_pos h0 _))).mpr
  have H' := mul_le_mul_of_nonneg_right H hn'.le
  have e : 8*(24*D/(n:ℝ))*(n:ℝ) = 192*D := by field_simp <;> ring
  rw [e] at H'
  exact (le_of_eq (by ring)).trans H'

#print axioms R41_finiteTerminalDelta_bound
end StrongMaximalEndpoint
