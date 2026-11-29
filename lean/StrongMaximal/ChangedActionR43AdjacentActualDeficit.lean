import StrongMaximal.ChangedActionR43AdjacentAuxLaw

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff

private theorem R43_first_from_second_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℝ→ℝ) (h₁ : Integrable (fun z => |X z|) μ) (h₂ : Integrable (fun z => (X z)^2) μ)
    (hV : (∫ z,(X z)^2 ∂μ)≤10) : (∫ z,|X z| ∂μ)≤11 := by
  let Y := fun z : ℝ => 1+(X z)^2
  have hY : Integrable Y μ := (integrable_const (1:ℝ)).add h₂
  have hP (z : ℝ) : |X z|≤Y z := by
    unfold Y
    nlinarith only [sq_abs (X z),sq_nonneg (|X z|-1)]
  have h : (∫ z,|X z| ∂μ)≤∫ z,Y z ∂μ := integral_mono h₁ hY hP
  have e : (∫ z,Y z ∂μ)=1+(∫ z,(X z)^2 ∂μ) := by
    unfold Y
    rw [integral_add (f:=fun _ : ℝ => (1:ℝ)) (integrable_const _) h₂,
      integral_const,probReal_univ,one_smul]
  rw [e] at h
  linarith only [h,hV]

set_option maxHeartbeats 3200000 in
theorem R43_signed_increment_shift_moments (a q : ℝ) (hq : 0≤q) (ha : |(1+q)*a|≤3) :
    let θ := -q
    let μ := tiltedIncrement a θ
    let X := fun z => saddleMean a θ-z
    Integrable (fun z => |X z|) μ ∧ Integrable (fun z => (X z)^2) μ ∧
    (∫ z,|X z| ∂μ)≤11 ∧ (∫ z,(X z)^2 ∂μ)≤10 := by
  intro θ μ X
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hI : Integrable X μ := by
    have H := tiltedIncrement_centered_pow_integrable a θ (saddleMean a θ) 1 hθ
    simpa only [pow_one] using H
  have h₂ : Integrable (fun z => (X z)^2) μ :=
    tiltedIncrement_centered_pow_integrable a θ (saddleMean a θ) 2 hθ
  have hV : (∫ z,(X z)^2 ∂μ)≤10 :=
    (actualTiltedCenteredMoment_two a θ hθ).trans_le (R43_negative_saddle_variance_ceiling a q hq ha)
  exact ⟨hI.abs,h₂,R43_first_from_second_integral μ X hI.abs h₂ hV,hV⟩

private theorem R43_bounded_signed_window_integrable (N : ℕ) (q C : ℝ) (hq : 0< q)
    (g : ℝ→ℝ) (hg : Continuous g) (hb : ∀ u, |g u|≤ C) :
    IntegrableOn (fun u => R43_signedLeftWeight N q u*g u) (Ioi (0:ℝ)) := by
  let W := R43_signedLeftWeight N q
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  have hI : IntegrableOn (fun u => |W u|) (Ioi (0:ℝ)) := by
    simpa only [W,pow_zero,one_mul] using (R43_signedLeft_abs_moment N 0 hq).1
  refine (hI.mul_const C).mono' (hW.mul hg).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

set_option maxHeartbeats 7300000 in
/-- Actual centered density and signed deficit numerator on adjacent integer
times: only the signed tilt is frozen, not the physical state. -/
theorem R43_actual_adjacent_signed_numerator :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q x : ℝ) (N n : ℕ),
      0< q → q≤1/12 → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let τ := Real.sqrt ((n+16:ℕ):ℝ)
      let g := actualCenteredTiltedDensity a (-q) (n+15)
      let G := actualCenteredTiltedDensity a (-q) (n+16)
      let W := R43_signedLeftWeight N q
      let D := (C/τ^3)*(|x|+11)+((C/τ^3)/2)*(x^2+10)
      let E := (C/τ^3)*(|x|+11)
      |g x-G 0|≤ D ∧
      |(∫ u : ℝ in Ioi 0,W u*g (x-u))-(∫ u : ℝ in Ioi 0,W u*G (-u))|≤
        D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)) := by
  let C := 2* |R41_centerConst 1|+32*R41_densityConst 2
  have hD (j : ℕ) : 0≤ R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hC : 0≤ C := by unfold C; positivity [hD 2]
  refine ⟨C,hC,?_⟩
  intro a q x N n hq hq' ha hCut hSkew hErr τ g G W D E
  let θ := -q
  let μ := tiltedIncrement a θ
  let X := fun z => saddleMean a θ-z
  let B := C/τ^3
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hτ : 0<τ := by unfold τ; positivity
  have hB : 0≤ B := by unfold B; positivity
  have hg₀ := R43_signed_centered_bounds a q n hq hq' ha hCut hSkew hErr
  have hG : Continuous G := R41_actualCenteredDensity_continuous a θ (by omega)
  have hg : ContDiff ℝ 2 g := hg₀.1
  have hd : |deriv g 0|≤ B := by
    have b := hg₀.2.2.1
    change |deriv g 0|≤2*R41_centerConst 1/(((n+16:ℕ):ℝ)*τ) at b
    have e : τ^2=((n+16:ℕ):ℝ) := Real.sq_sqrt (by positivity)
    rw [← e,show τ^2*τ=τ^3 by ring] at b
    refine b.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    unfold C
    linarith only [le_abs_self (R41_centerConst 1),hD 2]
  have hb (u : ℝ) : |iteratedDeriv 2 g u|≤ B := by
    have h := (R43_signed_spatial_density_jets a q n hq.le hq' ha).2 2 (by decide) u
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity : 0≤τ^3))
    unfold C
    linarith only [abs_nonneg (R41_centerConst 1)]
  let V := 32*R41_densityConst 0/τ
  have hgv (u : ℝ) : |g u|≤ V := by
    have h := (R43_signed_spatial_density_jets a q n hq.le hq' ha).2 0 (by decide) u
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using h
  let τ' := Real.sqrt ((n+1+16:ℕ):ℝ)
  let V' := 32*R41_densityConst 0/τ'
  have hGv (u : ℝ) : |G u|≤ V' := by
    have h := (R43_signed_spatial_density_jets a q (n+1) hq.le hq' ha).2 0 (by decide) u
    simpa only [iteratedDeriv_zero,zero_add,pow_one,show n+1+15=n+16 by omega] using h
  have hgX (u : ℝ) : Integrable (fun z => g (X z-u)) μ := by
    apply Integrable.of_bound ((hg.continuous.comp (by unfold X; fun_prop)).aestronglyMeasurable) V
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact hgv _
  have he (u : ℝ) : G (-u)=∫ z,g (X z-u) ∂μ := by
    have H := R43_actual_centered_density_succ a q n hq.le hq' ha (-u)
    change G (-u)=∫ z,g (-u+X z) ∂μ at H
    simpa only [sub_eq_add_neg,add_comm (-u)] using H
  obtain ⟨hX₁,hX₂,hm₁,hm₂⟩ := R43_signed_increment_shift_moments a q hq.le ha
  have hXI₁ : Integrable (fun z => |X z|) μ := hX₁
  have hXI₂ : Integrable (fun z => (X z)^2) μ := hX₂
  have hInt₁ : IntegrableOn (fun u => W u*g (x-u)) (Ioi (0:ℝ)) :=
    R43_bounded_signed_window_integrable N q V hq _ (hg.continuous.comp (by fun_prop)) (fun u => hgv _)
  have hInt₂ : IntegrableOn (fun u => W u*G (-u)) (Ioi (0:ℝ)) :=
    R43_bounded_signed_window_integrable N q V' hq _ (hG.comp continuous_neg) (fun u => hGv _)
  have hNow := R43_predecessor_density_expectation_shift μ g X B x 0 11 10 hB hg hb (hgX 0)
    hXI₁ hXI₂ hm₁ hm₂
  rw [← he 0] at hNow
  simp only [sub_zero,neg_zero,abs_zero,mul_zero,add_zero] at hNow
  have hDef := R43_predecessor_signed_deficit_shift μ N q B x 11 10 g G X hq hB (by norm_num)
    (by norm_num) hg hG hb hgX hXI₁ hXI₂ hm₁ hm₂ he hInt₁ hInt₂
  have hs : 0≤ |x|+11 := by positivity
  have hD' := add_le_add (mul_le_mul_of_nonneg_right hd hs)
    (le_refl ((B/2)*(x^2+10)))
  refine ⟨hNow.trans hD',hDef.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right hD' (by positivity)) le_rfl

#print axioms R43_signed_increment_shift_moments
#print axioms R43_actual_adjacent_signed_numerator
end StrongMaximalEndpoint
