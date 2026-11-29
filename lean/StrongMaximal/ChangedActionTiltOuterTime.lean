import StrongMaximal.ChangedActionTiltOuterUniform

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff

noncomputable def R41_powerTailConstant (C : ℝ) (t n : ℕ) : ℝ :=
  5*(1+8*C*(t:ℝ))^3*(1/Real.sqrt 2)^n

theorem R41_outer_weighted_numeric {C : ℝ} (hC : 0≤C) {u : ℝ} (hu : 1≤|u|)
    (n k : ℕ) :
    let m := n+k+8
    let t := m+4
    let U := C*(1+|u|)^3/|u|
    |u|^k*(5*(1+(t:ℝ)*U)^3*(1/Real.sqrt (1+u^2))^m) ≤
      R41_powerTailConstant C t n * |u|⁻¹^2 := by
  let m := n+k+8
  let t := m+4
  let b := |u|
  let ρ := 1/Real.sqrt (1+u^2)
  let σ := 1/Real.sqrt 2
  let U := C*(1+b)^3/b
  let A := 1+8*C*(t:ℝ)
  have hb : 0<b := by unfold b; linarith
  have hb1 : 1≤b := hu
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hσ : 0≤σ := by unfold σ; positivity
  have hρb : ρ≤b⁻¹ := by
    unfold ρ
    rw [← one_div]
    apply one_div_le_one_div_of_le hb
    have h := Real.sqrt_le_sqrt (show u^2≤1+u^2 by linarith)
    rw [Real.sqrt_sq_eq_abs] at h
    exact h
  have hρσ : ρ≤σ := by
    unfold ρ σ
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    have h := pow_le_pow_left₀ zero_le_one hb1 2
    unfold b at h
    rw [sq_abs] at h
    linarith
  have hU0 : 0≤U := by unfold U; positivity
  have hU : U≤8*C*b^2 := by
    unfold U
    apply (div_le_iff₀ hb).2
    have h := pow_le_pow_left₀ (show 0≤1+b by positivity) (show 1+b≤2*b by linarith) 3
    have h' := mul_le_mul_of_nonneg_left h hC
    nlinarith only [h']
  have hA : 0≤A := by unfold A; positivity
  have hB : 1+(t:ℝ)*U≤A*b^2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hb1 2
    have ht := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α:=ℝ) t)
    unfold A
    nlinarith only [ht,h1]
  have hP : ρ^m≤σ^n*(b⁻¹)^(k+8) := by
    unfold m
    rw [show n+k+8=n+(k+8) by omega,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hρ hρσ _) (pow_le_pow_left₀ hρ hρb _)
      (by positivity) (by positivity)
  change b^k*(5*(1+(t:ℝ)*U)^3*ρ^m)≤ (5*A^3*σ^n)*b⁻¹^2
  calc
    _ ≤ b^k*(5*(A*b^2)^3*(σ^n*b⁻¹^(k+8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hB 3) (by norm_num)) hP
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul,show (2:ℕ)*3=6 by decide,
        show k+8=(k+6)+2 by omega,pow_add b⁻¹ (k+6) 2]
      have hB' : b^k*b^6*b⁻¹^(k+6)=1 := by
        rw [← pow_add,← mul_pow,mul_inv_cancel₀ hb.ne',one_pow]
      calc
        _ = (5*A^3*σ^n)*(b^k*b^6*b⁻¹^(k+6))*b⁻¹^2 := by ring
        _ = _ := by rw [hB',mul_one]

/-- Pointwise outer-frequency majorant for genuine lattice-free centered
reference sums. Its integrable u^{-2} factor is uniform in the tilt. -/
theorem R41_actual_power_outer_weighted :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ u : ℝ) (n k j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → 1≤|u| → j≤3 →
      let t := (n+k+8)+4
      |u|^k*‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ‖ ≤
        R41_powerTailConstant C t n * |u|⁻¹^2 := by
  obtain ⟨C,hC,hC'⟩ := R41_trueCenteredFactor_outer_eta_all
  refine ⟨C,hC,?_⟩
  intro a θ u n k j ha hθ0 hθ1 hu hj
  let P := fun x => R41_trueCenteredFactor a x u
  let m := n+k+8
  let t := m+4
  let S := fun x => P x^t
  let ρ := 1/Real.sqrt (1+u^2)
  let U := C*(1+|u|)^3/|u|
  let B := (1+(t:ℝ)*U)^3*ρ^m
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hp : ContDiffOn ℝ ⊤ P (Iio 1) :=
    R41_eta_slice_smooth R41_trueCenteredFactor_joint_smooth a u
  have hx : θ∈Iio (1:ℝ) := hθ
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hρ1 : ρ≤1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg u])
  have h0p : ‖P θ‖≤ρ := R41_trueCenteredFactor_norm_bound a θ u hθ0 hθ
  have hp₁ := hC' a θ u 1 ha hθ0 hθ1 hu (by decide)
  simp only [iteratedDeriv_one] at hp₁
  have hp₂ := hC' a θ u 2 ha hθ0 hθ1 hu (by decide)
  have hp₃ := hC' a θ u 3 ha hθ0 hθ1 hu (by decide)
  obtain ⟨b0,b1,b2,b3⟩ := R41_normalized_powerJet_direct hρ hρ1 h0p hp₁ hp₂ hp₃ m
  obtain ⟨e1,e2,e3⟩ := R41_iteratedDeriv_power_jets isOpen_Iio hp hx (m+1)
  have hU : 0≤U := (norm_nonneg (deriv P θ)).trans hp₁
  have hB : 0≤B := by unfold B; positivity
  have hmR : (m:ℝ)+4=(t:ℝ) := by unfold t; push_cast; ring
  rw [hmR] at b0 b1 b2 b3
  have hmain : ‖iteratedDeriv j S θ‖≤5*B := by
    interval_cases j
    · rw [iteratedDeriv_zero]
      exact b0.trans (by linarith)
    · rw [iteratedDeriv_one]
      change deriv S θ = _ at e1
      rw [e1]
      exact b1.trans (by linarith)
    · change iteratedDeriv 2 S θ = _ at e2
      rw [e2]
      exact b2.trans (by linarith)
    · change iteratedDeriv 3 S θ = _ at e3
      rw [e3]
      exact b3
  change |u|^k*‖iteratedDeriv j S θ‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hmain (by positivity)).trans ?_
  unfold B
  have h := R41_outer_weighted_numeric (C:=C) (by linarith) hu n k
  convert h using 1
  ring

#print axioms R41_actual_power_outer_weighted
end StrongMaximalEndpoint
