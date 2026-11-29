import StrongMaximal.ChangedActionAllMoments

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- The finite terminal payoff has a uniform all-action relative change of
order 1/(t*θ), independently of the magnitude of the changed action. -/
theorem R41_all_action_normalized_payoff (a c θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    |(∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ)-1| ≤
      48*R41_payoffConst*changedActionMomentConst/((t:ℝ)*θ) := by
  let t := p+3
  let T := (t:ℝ)
  let H := normalizedTiltedPayoff a θ N t
  let y := saddleMean a θ
  let V := fun z => H (y-z)-H 0
  let L := R41_payoffConst
  let B := L/(T*θ)
  let A := 3*B*changedActionMomentConst
  have hθ1 : θ < 1 := by linarith
  have ha' : |a| ≤ 3 := by rwa [abs_of_nonneg ha]
  have ht : 1 ≤ T := by
    change 1 ≤ (t:ℝ)
    exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
  have hT : 0 < T := by linarith
  have hL : 0 ≤ L := R41_payoffConst_nonneg
  have hB : 0 ≤ B := div_nonneg hL (by positivity)
  have hA : 0 ≤ A := by unfold A; positivity [changedActionMomentConst_pos]
  have htθ : T*θ ≤ T :=
    (mul_le_mul_of_nonneg_left hθ1.le hT.le).trans_eq (by ring)
  have ht2 : T ≤ T^2 := by nlinarith only [mul_le_mul_of_nonneg_left ht hT.le]
  have ht2θ : T*θ ≤ T^2*θ := mul_le_mul_of_nonneg_right ht2 hθ0.le
  have hb1 := saddleMean_abs_le_five a θ ha ha3 hθ
  obtain ⟨h₁,h₂,h₃,hR⟩ := R41_actual_payoff_rates a θ hN hp ha' hθ0 hθ hCut hSkew hErr hWidth
  change |iteratedDeriv 1 H 0| ≤ B at h₁
  change |iteratedDeriv 2 H 0| ≤ L/T at h₂
  change |iteratedDeriv 3 H 0| ≤ L/(T^2*θ) at h₃
  have h₂' := h₂.trans (div_le_div_of_nonneg_left hL (mul_pos hT hθ0) htθ)
  have h₃' := h₃.trans (div_le_div_of_nonneg_left hL (mul_pos hT hθ0) ht2θ)
  have h₄' : L/T^2 ≤ B :=
    div_le_div_of_nonneg_left hL (mul_pos hT hθ0) (htθ.trans ht2)
  have hD : Measurable H := by
    unfold H normalizedTiltedPayoff
    simp_rw [div_eq_mul_inv]
    exact (show Measurable (fun x => centeredWeightedPayoff a θ N t x *
       (centeredWeightedPayoff a θ N (t+1) 0)⁻¹) from
      (measurable_centeredWeightedPayoff a θ N t hθ1).mul measurable_const).ennreal_toReal
  have hV : Measurable V := by
    unfold V
    exact (hD.comp (by fun_prop)).sub measurable_const
  have henv (z : ℝ) (hz : 0 ≤ z) : |V z| ≤ A*Real.exp ((1/4:ℝ)*z) := by
    let x := y-z
    let u := iteratedDeriv 1 H 0*x
    let v := iteratedDeriv 2 H 0/2*x^2
    let w := iteratedDeriv 3 H 0/6*x^3
    let R := tiltedPayoffThirdRemainder a θ N t
      (iteratedDeriv 1 H 0) (iteratedDeriv 2 H 0) (iteratedDeriv 3 H 0) x
    let M := changedActionMomentConst*Real.exp ((1/4:ℝ)*z)
    have hpart : V z = (u+v+w)+R := by
      change H x-H 0 = _
      unfold u v w R tiltedPayoffThirdRemainder H
      ring
    have hpow (j : ℕ) (hj : j ≤ 4) : |x|^j ≤ M :=
      changedAction_centered_pow_envelope hb1 hz j hj
    have hu : |u| ≤ B*M := by
      unfold u
      rw [abs_mul]
      exact mul_le_mul h₁ (by simpa using hpow 1 (by decide)) (abs_nonneg _) hB
    have hv : |v| ≤ (B/2)*M := by
      unfold v
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_pow]
      exact mul_le_mul (div_le_div_of_nonneg_right h₂' (by norm_num)) (hpow 2 (by decide))
        (by positivity) (by positivity)
    have hw : |w| ≤ (B/6)*M := by
      unfold w
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6),abs_pow]
      exact mul_le_mul (div_le_div_of_nonneg_right h₃' (by norm_num)) (hpow 3 (by decide))
        (by positivity) (by positivity)
    have hr : |R| ≤ B*M := (hR x).trans
      (mul_le_mul h₄' (hpow 4 le_rfl) (by positivity) hB)
    have h0 := abs_add_le (u+v+w) R
    have h1 := abs_add_le (u+v) w
    have h2 := abs_add_le u v
    have hpM : 0 ≤ B*M := by unfold M; positivity [changedActionMomentConst_pos]
    rw [hpart]
    rw [show A*Real.exp ((1/4:ℝ)*z) = (3*B)*M by unfold A M; ring]
    linarith only [h0,h1,h2,hu,hv,hw,hr,hpM]
  letI := tiltedIncrement_probability a θ hθ1
  letI := tiltedIncrement_probability c θ hθ1
  have hbound (d : ℝ) (hd : 0 ≤ d) :
      |∫ z, V z ∂tiltedIncrement d θ| ≤ 8*A :=
    tiltedIncrement_expGrowth_integral_abs_le d θ A hd hθ0.le hθ hA V hV henv
  have hI (d : ℝ) (hd : 0 ≤ d) : Integrable V (tiltedIncrement d θ) :=
    tiltedIncrement_expGrowth_integrable d θ A hd hθ0.le hθ hA V hV henv
  have hdecomp (d : ℝ) (hd : 0 ≤ d) :
      (∫ z, H (y-z) ∂tiltedIncrement d θ) = (∫ z, V z ∂tiltedIncrement d θ)+H 0 := by
    letI := tiltedIncrement_probability d θ hθ1
    have hE : (fun z => H (y-z)) = fun z => V z+H 0 := by
      funext z; unfold V; ring
    rw [hE,integral_add (hI d hd) (integrable_const _),integral_const]
    simp
  have haMean := normalizedTiltedPayoff_mean a θ hN t hθ0 hθ1
  change (∫ z, H (y-z) ∂tiltedIncrement a θ) = 1 at haMean
  rw [hdecomp a ha] at haMean
  change |(∫ z, H (y-z) ∂tiltedIncrement c θ)-1| ≤ _
  rw [hdecomp c hc,← haMean,add_sub_add_right_eq_sub]
  refine ((abs_sub _ _).trans (add_le_add (hbound c hc) (hbound a ha))).trans_eq ?_
  unfold A B L
  ring

#print axioms R41_all_action_normalized_payoff
end StrongMaximalEndpoint
