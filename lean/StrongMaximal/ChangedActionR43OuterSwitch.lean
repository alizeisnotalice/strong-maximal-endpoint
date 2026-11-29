import StrongMaximal.ChangedActionR43OuterDeficit
import StrongMaximal.ChangedActionR43ExactEarlyLedger

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_gammaBump_vanish_before_N_sub_one (N t : ℕ) (x : ℝ)
    (hx : x≤(N:ℝ)-1) : R43_gammaBump N t x=0 := by
  induction t generalizing x with
  | zero =>
    change R43_affineDeficit N x=0
    unfold R43_affineDeficit
    split_ifs with hx₀
    · have hN : 0<(N:ℝ) := by linarith only [hx,hx₀]
      have hE : Real.exp (-x)≤1/(1+x) := by
        rw [Real.exp_neg,← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp x)
      have h := div_le_div_of_nonneg_left hx₀.le (show 0<1+x by positivity)
        (show 1+x≤(N:ℝ) by linarith only [hx])
      have H : 1/(1+x)+x/(1+x)=1 := by field_simp [show 1+x≠0 by positivity]
      exact max_eq_left (by linarith only [hE,h,H])
    · rfl
  | succ t ih =>
    change (∫ z,R43_gammaBump N t (x-z) ∂incrementLaw 0)=0
    have h := integral_congr_ae (μ:=incrementLaw 0) (g:=fun _ : ℝ => (0:ℝ)) (by
      filter_upwards [R41_increment_nonneg_ae (a:=0) le_rfl] with z hz
      exact ih _ ((sub_le_self x hz).trans hx) :
      (fun z => R43_gammaBump N t (x-z)) =ᵐ[incrementLaw 0] (fun _ => 0))
    exact h.trans (integral_zero _ _)

set_option maxHeartbeats 5200000 in
/-- Actual early outer switch from the two-band bound and exact Poisson
quadratic, including the affine finite-terminal floor. -/
theorem R43_early_outer_switch_of_quadratic (a μ ℓ α κ r : ℝ) (s : ℕ→ℝ) (N n : ℕ)
    (hN : 0<N) (hn : 99≤n+15) (ha : 1≤a) (ha' : a≤3/2) (hμ : μ=1+Real.exp (-μ))
    (hα : 0≤α) (hκ : 0≤κ) (hs : 0 ≤ s (n+16))
    (hr : r≤(N:ℝ)-1) (hFloor : (μ-actionMean a)/(N:ℝ)≤κ)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let C := 28*R41_densityConst 0/halfNormalFloor
    let gap := saddleMean a 0-r/T
    0<gap → max 100 (2*C/gap)≤α*(actionP a/8)*T*(r/T-ℓ)^2 →
    R43_leftOuter μ N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  intro t T C gap hgap hquad
  let f := R41_referenceDensity a t r
  let v := (referencePayoff a N t r).toReal
  let V := R36_correctedReal a ℓ α s N t r
  let U := R41_poissonPotential a ℓ α s t r
  let j := n+13
  have hj : j+3=t := by unfold t j; omega
  have ha₀ : 0≤a := zero_le_one.trans ha
  have hf : 0≤f := (R41_referenceDensity_bounds ha₀ t r).1
  have hv : 0<v := (R36_reference_toReal_finite a hN t r).1
  have hD := R43_early_outer_deficit_two_bands a μ r N n hN hn ha ha' hμ hCut hSkew hErr hgap
  have hp : 0≤actionP a/8 := by positivity [actionP_pos a]
  have hJ : (actionP a/8)*T*f*(r/T-ℓ)^2≤R41_poisson a ℓ t r := by
    have eq := R36_poisson_closed_pointwise ha₀ ℓ j r
    simp only [hj] at eq
    rw [eq]
    unfold R36_closedPoisson
    rw [hj]
    have hp₁ := (actionP_pos a).le
    have hp₂ := sub_nonneg.mpr (actionP_le_one a)
    have hA : 0≤R36_actualPairFullDensity a j r := by
      unfold R36_actualPairFullDensity
      exact add_nonneg (R36_mixedDensity_nonneg _ _ _ _ _ hp₁ hp₂)
        (mul_nonneg (by positivity) (R36_mixedDensity_nonneg _ _ _ _ _ hp₁ hp₂))
    have hH := (R41_R36_harmonic_bounds t (by unfold t; omega)).1
    have h := mul_nonneg hp (mul_nonneg hA hH)
    change (actionP a/8)*T*f*(r/T-ℓ)^2≤(actionP a/8)*(T*(f*(r/T-ℓ)^2)+
      R36_actualPairFullDensity a j r*(R36_harmonic t-1))
    nlinarith only [h]
  have hDu : R43_trueDeficit a N t r≤U := by
    have H := mul_le_mul_of_nonneg_right hquad hf
    have h := mul_le_mul_of_nonneg_left hJ hα
    have hs₀ := mul_nonneg hs hf
    unfold U R41_poissonPotential
    change _≤α*R41_poisson a ℓ t r+s t*f
    nlinarith only [H,h,hs₀,hD]
  have hExp : v+U≤V := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (U/v)) hv.le
    have e : v*(U/v+1)=v+U := by field_simp [hv.ne'] <;> ring
    rw [e] at h
    exact h
  have hB := R43_gammaBump_vanish_before_N_sub_one N t r hr
  have hκt := mul_le_mul_of_nonneg_right hFloor (Nat.cast_nonneg (α:=ℝ) t)
  have hReal : R43_leftOuterReal μ N t r≤V+κ*T := by
    unfold R43_leftOuterReal
    rw [hB]
    unfold R43_trueDeficit at hDu
    change 1-r/(N:ℝ)+T*actionMean a/N-v≤U at hDu
    change 1-r/(N:ℝ)+T*μ/N+0≤V+κ*T
    simp only [div_eq_mul_inv] at hDu hκt ⊢
    nlinarith only [hDu,hκt,hExp]
  have hfin : R41_expPhasePayoff a ℓ α s N t r≠⊤ :=
    ENNReal.mul_ne_top (R36_reference_toReal_finite a hN t r).2 (weightExp_ne_top _)
  unfold R43_leftOuter R43_innerPayoff
  rw [← ENNReal.ofReal_toReal hfin,R36_expPhasePayoff_toReal,← ENNReal.ofReal_add (by unfold R36_correctedReal; positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hReal

#print axioms R43_gammaBump_vanish_before_N_sub_one
#print axioms R43_early_outer_switch_of_quadratic
end StrongMaximalEndpoint
