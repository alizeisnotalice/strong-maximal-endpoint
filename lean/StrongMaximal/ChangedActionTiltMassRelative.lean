import StrongMaximal.ChangedActionMillsFiniteJet

namespace StrongMaximalEndpoint

theorem R41_terminalRatio_relative {N θ : ℝ} (hN : 1 ≤ N) (hθ : 0 < θ) :
    let r := R41_terminalRatio N θ
    0 < r ∧
    θ*|R41_terminalRatio1 N θ| ≤ r ∧
    θ^2*|R41_terminalRatio2 N θ| ≤ 2*r ∧
    θ^3*|R41_terminalRatio3 N θ| ≤ 6*r := by
  let d := R41_terminalD N θ
  let r := R41_terminalRatio N θ
  let v := (N-1)*θ/d
  have hd : 1 ≤ d := by unfold d R41_terminalD; nlinarith only [mul_nonneg (sub_nonneg.mpr hN) hθ.le]
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hi : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
  have hv0 : 0 ≤ v := by unfold v; positivity [sub_nonneg.mpr hN]
  have hv : v ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    unfold d R41_terminalD
    linarith
  have hr : 0 < r := by unfold r R41_terminalRatio; change 0 < N*θ/d; positivity
  refine ⟨hr,?_,?_,?_⟩
  · have he : θ*|R41_terminalRatio1 N θ| = r*d⁻¹ := by
      unfold R41_terminalRatio1 r R41_terminalRatio
      change θ*|N/d^2| = N*θ/d*d⁻¹
      rw [abs_of_nonneg (by positivity : 0 ≤ N/d^2)]
      field_simp
    rw [he]
    simpa using mul_le_mul_of_nonneg_left hi hr.le
  · have he : θ^2*|R41_terminalRatio2 N θ| = 2*r*v*d⁻¹ := by
      unfold R41_terminalRatio2 r R41_terminalRatio v
      change θ^2*|(-2*N*(N-1))/d^3| = 2*(N*θ/d)*((N-1)*θ/d)*d⁻¹
      have hm : (-2*N*(N-1))/d^3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith only [mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hN)]) (by positivity)
      rw [abs_of_nonpos hm]
      field_simp
      <;> ring
    rw [he]
    calc
      _ ≤ 2*r*1*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hi (by positivity) (by positivity)
      _ = _ := by ring
  · have he : θ^3*|R41_terminalRatio3 N θ| = 6*r*v^2*d⁻¹ := by
      unfold R41_terminalRatio3 r R41_terminalRatio v
      change θ^3*|(6*N*(N-1)^2)/d^4| = 6*(N*θ/d)*((N-1)*θ/d)^2*d⁻¹
      rw [abs_of_nonneg (by positivity : 0 ≤ (6*N*(N-1)^2)/d^4)]
      field_simp
      <;> ring
    rw [he]
    have hv2 : v^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hv hv0,hv]
    calc
      _ ≤ 6*r*1*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity)) hi (by positivity) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Each inverse terminal mass derivative retains the actual inverse mass
as a factor, uniformly in the finite horizon. -/
theorem R41_terminal_inverse_relative (N : ℕ) (hN : 0 < N) {θ : ℝ}
    (hθ : 0 < θ) (h1 : θ ≤ 1/2) :
    let I := (terminalTiltMoment N 0 θ)⁻¹
    0 < I ∧ θ*|R41_terminalInverse1 N θ| ≤ 3*I ∧
      θ^2*|R41_terminalInverse2 N θ| ≤ 8*I ∧ θ^3*|R41_terminalInverse3 N θ| ≤ 24*I := by
  let r := R41_terminalRatio (N:ℝ) θ
  let P := θ*(1-θ)
  let Q := 1-2*θ
  let B₁ := θ*|R41_terminalRatio1 (N:ℝ) θ|
  let B₂ := θ^2*|R41_terminalRatio2 (N:ℝ) θ|
  let B₃ := θ^3*|R41_terminalRatio3 (N:ℝ) θ|
  have hp : 0 < P := mul_pos hθ (by linarith)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hr,hB₁,hB₂,hB₃⟩ := R41_terminalRatio_relative hN' hθ
  change 0 < r at hr
  change B₁ ≤ r at hB₁
  change B₂ ≤ 2*r at hB₂
  change B₃ ≤ 6*r at hB₃
  have hQ : θ*|Q| ≤ 2*P := by
    unfold Q P
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*θ)]
    nlinarith only [hθ]
  have hP : θ^2 ≤ P := by
    unfold P
    nlinarith only [mul_nonneg hθ.le (show 0 ≤ 1-2*θ by linarith)]
  dsimp only
  rw [R41_terminalMass_inverse_eq N hN hθ (by linarith)]
  change 0 < P*r ∧ _ ≤ 3*(P*r) ∧ _ ≤ 8*(P*r) ∧ _ ≤ 24*(P*r)
  refine ⟨mul_pos hp hr,?_,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left
      (abs_add_le (Q*r) (P*R41_terminalRatio1 (N:ℝ) θ)) hθ.le
    change θ*|R41_terminalInverse1 N θ| ≤ _ at H
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hp] at H
    apply H.trans
    have ha := mul_le_mul_of_nonneg_right hQ hr.le
    have hb := mul_le_mul_of_nonneg_left hB₁ hp.le
    dsimp only [B₁] at hb
    nlinarith only [ha,hb]
  · have H := mul_le_mul_of_nonneg_left
      (abs_add_le (-2*r+2*Q*R41_terminalRatio1 (N:ℝ) θ) (P*R41_terminalRatio2 (N:ℝ) θ))
      (sq_nonneg θ)
    have H₀ := mul_le_mul_of_nonneg_left (abs_add_le (-2*r) (2*Q*R41_terminalRatio1 (N:ℝ) θ)) (sq_nonneg θ)
    change θ^2*|R41_terminalInverse2 N θ| ≤ _ at H
    simp only [abs_mul,abs_of_pos hp,abs_of_pos hr] at H H₀
    norm_num at H H₀
    have ha := mul_le_mul_of_nonneg_right hP hr.le
    have hb := mul_le_mul hQ hB₁ (by unfold B₁; positivity) (by positivity)
    have hc := mul_le_mul_of_nonneg_left hB₂ hp.le
    dsimp only [B₁,B₂] at hb hc
    nlinarith only [H,H₀,ha,hb,hc]
  · have H := mul_le_mul_of_nonneg_left
      (abs_add_le (-6*R41_terminalRatio1 (N:ℝ) θ + 3*Q*R41_terminalRatio2 (N:ℝ) θ)
        (P*R41_terminalRatio3 (N:ℝ) θ)) (pow_nonneg hθ.le 3)
    have H₀ := mul_le_mul_of_nonneg_left (abs_add_le (-6*R41_terminalRatio1 (N:ℝ) θ)
      (3*Q*R41_terminalRatio2 (N:ℝ) θ)) (pow_nonneg hθ.le 3)
    change θ^3*|R41_terminalInverse3 N θ| ≤ _ at H
    simp only [abs_mul,abs_of_pos hp] at H H₀
    norm_num at H H₀
    have ha := mul_le_mul hP hB₁ (by unfold B₁; positivity) hp.le
    have hb := mul_le_mul hQ hB₂ (by unfold B₂; positivity) (by positivity)
    have hc := mul_le_mul_of_nonneg_left hB₃ hp.le
    dsimp only [B₁,B₂,B₃] at ha hb hc
    nlinarith only [H,H₀,ha,hb,hc]

#print axioms R41_terminal_inverse_relative
end StrongMaximalEndpoint
