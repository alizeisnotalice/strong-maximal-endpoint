import StrongMaximal.ChangedActionR36PayoffRatio

namespace StrongMaximalEndpoint

noncomputable def R36_signedRatioConst :=
  max (12*R41_densityConst 0/R41_zeroTiltFloorConst)
    (max (134/R41_zeroTiltFloorConst) (67/R36_smallTiltFloor))

theorem R36_signedRatioConst_nonneg : 0 ≤ R36_signedRatioConst :=
  le_trans (by positivity [R36_smallTiltFloor_pos] :
    0≤67/R36_smallTiltFloor) ((le_max_right _ _).trans (le_max_right _ _))

set_option maxHeartbeats 1900000 in
theorem R36_signed_payoff_ratio (a μ θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (htN : p+3≤N) (ha : 0 ≤ a) (ha' : |a|≤3)
    (hμ : μ=1+Real.exp (-μ)) (hθ : θ≤1/32)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) (w : ℝ) (hw : 0 ≤ w) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let v := fun x => (referencePayoff a N t x).toReal
    v (r-w)≤R36_signedRatioConst*v r*Real.exp (w/32) := by
  intro t r v
  have ht : θ<1 := by linarith
  have hr : 0≤r := by unfold r; positivity [R41_saddleMean_positive a θ ha ht]
  have hm₀ : 0 ≤ μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hm₂ : μ≤2 := by
    have e := Real.exp_le_exp.mpr (by linarith only [hm₀] : -μ≤0)
    rw [Real.exp_zero] at e
    linarith only [hμ,e]
  have hT : (t:ℝ)≤N := by exact_mod_cast htN
  have hN' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hA : (t:ℝ)*μ/N≤2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul hT hm₂ hm₀ (Nat.cast_nonneg (α:=ℝ) N)]
  have hg : max 0 (-(r-w))/(N:ℝ)≤w := by
    refine (div_le_div_of_nonneg_right (max_le hw (by linarith only [hr]))
      (Nat.cast_nonneg _)).trans (div_le_self hw hN')
  have eh : v (r-w)≤3+w := by
    have H := R36_reference_real_upper_left a μ ha hμ N t (r-w)
    change v (r-w)≤ _ at H
    linarith only [H,hA,hg]
  have he : 3+w≤67*Real.exp (w/32) := by
    have h := Real.add_one_le_exp (w/32)
    have e := Real.one_le_exp_iff.mpr (show 0≤w/32 by positivity)
    linarith only [h,e]
  have hv : 0≤v r := ENNReal.toReal_nonneg
  have hBasic (L C : ℝ) (hL : 0 < L) (hF : L≤v r) (hC : 67/L≤C) (hG : C≤R36_signedRatioConst) :
      v (r-w)≤R36_signedRatioConst*v r*Real.exp (w/32) := by
    have H : 67≤(67/L)*v r := by
      have e := (mul_le_mul_of_nonneg_left hF (show 0≤67/L by positivity))
      refine (le_of_eq ?_).trans e
      field_simp [hL.ne']
    refine eh.trans (he.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (H.trans (mul_le_mul_of_nonneg_right (hC.trans hG) hv)) (Real.exp_nonneg _)
  by_cases hθn : θ≤0
  · have e := R36_saddle_mean_mono a (show θ∈Set.Iio 1 from ht)
      (show (0:ℝ)∈Set.Iio 1 from (zero_lt_one : (0:ℝ)<1)) hθn
    have h := R36_left_of_mean_reference_floor a N (p:=p) (by omega) hN ha' r
      (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)) hCut hSkew hErr
    exact hBasic (R41_zeroTiltFloorConst/2) (134/R41_zeroTiltFloorConst)
      (by positivity [R41_zeroTiltFloorConst_pos]) h (by ring_nf; rfl)
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hpθ : 0 < θ := lt_of_not_ge hθn
    have hθ12 : θ≤1/12 := hθ.trans (by norm_num)
    by_cases hW : 1≤(t:ℝ)*θ^2
    · have H := R36_positive_payoff_ratio_large_tilt a θ hN hp htN ha'
        hpθ hθ12 hCut hSkew hErr hW w
      have g := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hw)
      rw [show (1/32:ℝ)*w=w/32 by ring] at g
      exact H.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hv) g (Real.exp_nonneg _)
        (mul_nonneg R36_signedRatioConst_nonneg hv))
    · have h := R36_small_tilt_actual_payoff_floor a θ N hN (p:=p) (by omega) ha' hpθ.le hθ12
        hCut hSkew hErr (lt_of_not_ge hW).le
      exact hBasic R36_smallTiltFloor (67/R36_smallTiltFloor)
        R36_smallTiltFloor_pos h le_rfl ((le_max_right _ _).trans (le_max_right _ _))

#print axioms R36_signed_payoff_ratio
end StrongMaximalEndpoint
