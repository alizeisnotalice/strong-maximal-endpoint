import StrongMaximal.ChangedActionR43AuxRatioJets

namespace StrongMaximalEndpoint
open Set Filter
open scoped ContDiff Topology

private theorem R43_abs_product_div (d r b c : ℝ) (hc : 0<c)
    (hd : c≤d) (hr : |d*r|≤b) : |r|≤b/c := by
  apply (le_div_iff₀ hc).2
  rw [abs_mul,abs_of_pos (hc.trans_le hd)] at hr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg r)).trans hr

set_option maxHeartbeats 5200000 in
/-- Quantitative centered quotient: on the common scale τ, the normalized
derivative of order j costs one power τ⁻ʲ, rather than a power of the tilt. -/
theorem R43_spatial_ratio_four_rates (F G : ℝ→ℝ) (τ c C : ℝ)
    (hτ : 0<τ) (hc : 0<c) (hC : 0≤C)
    (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    (hd : c≤τ*G 0)
    (hFb : ∀ j≤3, |τ^(j+1)*iteratedDeriv j F 0|≤C)
    (hGb : ∀ j≤3, |τ^(j+1)*iteratedDeriv j G 0|≤C) :
    let R := F/G
    let C₀ := C/c
    let C₁ := C*(1+C₀)/c
    let C₂ := C*(1+C₀+2*C₁)/c
    let C₃ := C*(1+C₀+3*C₁+3*C₂)/c
    |R 0|≤C₀ ∧ |τ*deriv R 0|≤C₁ ∧
    |τ^2*iteratedDeriv 2 R 0|≤C₂ ∧ |τ^3*iteratedDeriv 3 R 0|≤C₃ := by
  intro R C₀ C₁ C₂ C₃
  let d := τ*G 0
  have hd₀ : 0<d := hc.trans_le hd
  have hG₀ : G 0≠0 := by
    intro h
    have e : d=0 := by unfold d; rw [h,mul_zero]
    exact hd₀.ne' e
  let r := fun j : ℕ => τ^j*iteratedDeriv j R 0
  let f := fun j : ℕ => τ^(j+1)*iteratedDeriv j F 0
  let g := fun j : ℕ => τ^(j+1)*iteratedDeriv j G 0
  have hf (j : ℕ) (hj : j≤3) : |f j|≤C := hFb j hj
  have hg (j : ℕ) (hj : j≤3) : |g j|≤C := hGb j hj
  have H := (R43_spatial_ratio_jet_recurrence F G hF hG hG₀).2
  change ∀ j≤3, G 0*iteratedDeriv j R 0=iteratedDeriv j F 0-
    ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i R 0*iteratedDeriv (j-i) G 0 at H
  have h0 := H 0 (by decide)
  have h1 := H 1 (by decide)
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  norm_num [Finset.sum_range_succ,Nat.choose] at h0 h1 h2 h3
  have e0 : d*r 0=f 0 := by
    unfold d r f
    simp only [iteratedDeriv_zero,iteratedDeriv_one]
    linear_combination τ*h0
  have e1 : d*r 1=f 1-r 0*g 1 := by
    unfold d r f g
    simp only [iteratedDeriv_zero,iteratedDeriv_one]
    linear_combination τ^2*h1
  have e2 : d*r 2=f 2-r 0*g 2-2*r 1*g 1 := by
    unfold d r f g
    simp only [iteratedDeriv_zero,iteratedDeriv_one]
    linear_combination τ^3*h2
  have e3 : d*r 3=f 3-r 0*g 3-3*r 1*g 2-3*r 2*g 1 := by
    unfold d r f g
    simp only [iteratedDeriv_zero,iteratedDeriv_one]
    linear_combination τ^4*h3
  have hc₀ : 0≤C₀ := by unfold C₀; positivity
  have hc₁ : 0≤C₁ := by unfold C₁; positivity
  have hc₂ : 0≤C₂ := by unfold C₂; positivity
  have hr₀ : |r 0|≤C₀ := R43_abs_product_div d _ _ c hc hd (e0 ▸ hf 0 (by decide))
  have hmul (k i j : ℕ) (L : ℝ) (hi : |r i|≤L) (hj : j≤3) (hL : 0≤L) :
      |(k:ℝ)*r i*g j|≤(k:ℝ)*L*C := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)) (hg j hj) (abs_nonneg _) (by positivity)
  have b01 (j : ℕ) (hj : j≤3) : |r 0*g j|≤C₀*C := by
    simpa only [Nat.cast_one,one_mul] using hmul 1 0 j C₀ hr₀ hj hc₀
  have hr₁ : |r 1|≤C₁ := by
    apply R43_abs_product_div d _ _ c hc hd
    rw [e1]
    exact ((abs_sub _ _).trans (add_le_add (hf 1 (by decide)) (b01 1 (by decide)))).trans_eq (by ring)
  have b2 (j : ℕ) (hj : j≤3) : |f j-r 0*g j|≤C+C₀*C :=
    (abs_sub _ _).trans (add_le_add (hf j hj) (b01 j hj))
  have hr₂ : |r 2|≤C₂ := by
    apply R43_abs_product_div d _ _ c hc hd
    rw [e2]
    have hb := hmul 2 1 1 C₁ hr₁ (by decide) hc₁
    simp only [Nat.cast_ofNat] at hb
    exact ((abs_sub _ _).trans (add_le_add (b2 2 (by decide)) hb)).trans_eq (by ring)
  have hr₃ : |r 3|≤C₃ := by
    apply R43_abs_product_div d _ _ c hc hd
    rw [e3]
    have hb := hmul 3 1 2 C₁ hr₁ (by decide) hc₁
    have hb' := hmul 3 2 1 C₂ hr₂ (by decide) hc₂
    simp only [Nat.cast_ofNat] at hb hb'
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (b2 3 (by decide)) hb)) hb')).trans_eq (by ring)
  exact ⟨by simpa only [r,pow_zero,one_mul,iteratedDeriv_zero] using hr₀,
    by simpa only [r,pow_one,iteratedDeriv_one] using hr₁,hr₂,hr₃⟩

#print axioms R43_spatial_ratio_four_rates
end StrongMaximalEndpoint
