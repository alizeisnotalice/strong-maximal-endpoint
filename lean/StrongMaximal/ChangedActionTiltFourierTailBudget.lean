import StrongMaximal.ChangedActionTiltFourierMixed

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex

theorem R41_geometric_power_bound {n : ℕ} (hn : 0<n) (p : ℕ) :
    (1/Real.sqrt 2)^n ≤ (p.factorial:ℝ)/((Real.log (Real.sqrt 2))*(n:ℝ))^p := by
  let d := Real.log (Real.sqrt 2)
  have hroot : 1<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hd : 0<d := Real.log_pos hroot
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hF : 0<(p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := Real.pow_div_factorial_le_exp (x:=d*(n:ℝ)) (by positivity) p
  have he : 1/Real.sqrt 2=Real.exp (-d) := by
    unfold d
    rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans hroot),one_div]
  rw [he,← Real.exp_nat_mul,show (n:ℝ)*(-d)=-(d*n) by ring,Real.exp_neg]
  have hI := one_div_le_one_div_of_le (div_pos (pow_pos (mul_pos hd hn0) _) hF) h
  simpa [one_div_div,one_div] using hI

theorem R41_powerTailConstant_n14 {C : ℝ} (hC : 0≤C) {n : ℕ} (hn : 0<n) :
    R41_powerTailConstant C (n+14) n ≤
      (5*(1+120*C)^3*((5:ℕ).factorial:ℝ)/(Real.log (Real.sqrt 2))^5)/(n:ℝ)^2 := by
  let d := Real.log (Real.sqrt 2)
  let b := 1+120*C
  have hd : 0<d := Real.log_pos ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hA : 1+8*C*((n+14:ℕ):ℝ)≤b*(n:ℝ) := by
    unfold b
    push_cast
    have H := mul_nonneg hC (sub_nonneg.mpr hn1)
    nlinarith only [H,hn1]
  have h3 := pow_le_pow_left₀ (by positivity) hA 3
  have hg := R41_geometric_power_bound hn 5
  unfold R41_powerTailConstant
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hg (by positivity) (by positivity)).trans_eq ?_
  change 5*(b*(n:ℝ))^3*(((5:ℕ).factorial:ℝ)/(d*(n:ℝ))^5) = 5*b^3*((5:ℕ).factorial:ℝ)/d^5/(n:ℝ)^2
  rw [mul_pow,mul_pow]
  field_simp [hn0.ne', hd.ne']
  <;> ring

theorem R41_highFreq_integral_n14 :
    ∃ A : ℝ, 0≤A ∧ ∀ (a θ : ℝ) (n k j : ℕ) (x : ℝ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n → k≤2 → j≤3 →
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
  refine ⟨B*I, mul_nonneg hB0 hI,?_⟩
  intro a θ n k j x ha h0 h1 hn hk hj
  let r := n+(2-k)
  have he : (r+k+8)+4=n+14 := by unfold r; omega
  have hr : n≤r := by unfold r; omega
  have hD : MeasurableSet D :=
    measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ=>|x|))
  have hF := (R41_fourierJet_integrable a (n+14) k j x θ (by omega) hj ha h0 h1).norm
  let σ := 1/Real.sqrt 2
  have hσ0 : 0≤σ := by unfold σ; positivity
  have hσ1 : σ≤1 := by
    unfold σ
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have htail : R41_powerTailConstant C (n+14) r ≤ R41_powerTailConstant C (n+14) n := by
    unfold R41_powerTailConstant
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ0 hσ1 hr) (by positivity)
  let A := R41_powerTailConstant C (n+14) n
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
      change A*I ≤ B*I/(n:ℝ)^2
      exact (mul_le_mul_of_nonneg_right (R41_powerTailConstant_n14 hC0 hn) hI).trans_eq (by ring)

#print axioms R41_highFreq_integral_n14
end StrongMaximalEndpoint
