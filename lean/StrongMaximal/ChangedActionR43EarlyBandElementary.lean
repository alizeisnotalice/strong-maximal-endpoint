import StrongMaximal.ChangedActionR43PhysicalEarlyLeftClip
import StrongMaximal.ChangedActionR43MatchedDriftTimeDecay

namespace StrongMaximalEndpoint

set_option maxHeartbeats 19000000 in
/-- Elementary large-time comparison used uniformly in the left band.
Choosing time after the error tolerance avoids exchanging the quantifiers
over the terminal, time, and negative tilt. -/
theorem R43_early_band_elementary_threshold (U u R₀ : ℝ)
    (hU : 0 ≤ U) (hu : 0<u) (hu₁ : u ≤ 1) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (T N q τ : ℝ),
      T₀ ≤ T → T^2 ≤ N → 0<q → Real.log T ≤ T*q^2 →
      T*q^3 ≤ U^3 → Real.sqrt T/5 ≤ τ →
      let w := T^((1:ℝ)/24)
      let z := T^((1:ℝ)/12)
      let W := Real.sqrt T*(q/2)
      R₀ ≤ w ∧ 1/w ≤ u ∧ 1 ≤ w ∧ w^24=T ∧ z=w^2 ∧ Real.sqrt T=w^12 ∧
      1/u ≤ W ∧ 1/W ≤ u ∧ q ≤ u ∧
      1/T ≤ u ∧ 1/z ≤ u ∧ 1/((N:ℝ)*(q/2)) ≤ u ∧
      1/(T*(q/2)^2) ≤ u ∧ 1/(T*(q/2)) ≤ u ∧
      Real.log T/τ ≤ 120*u ∧ Real.log T/(τ^2*(q/2)) ≤ 600*u ∧
      Real.log T/(τ^3*(q/2)^2) ≤ 3000*u := by
  let M := max (max (1+U/u) (1/u)) (max 1 R₀)
  let T₀ := max (M^24) (Real.exp (4/u^2))
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀ : 0<M := (by norm_num : (0:ℝ)<1).trans_le hM
  have hT₀ : 1 ≤ T₀ := (one_le_pow₀ hM).trans (le_max_left _ _)
  refine ⟨T₀,hT₀,?_⟩
  intro T N q τ hlarge hN hq hL hUp hτ w z W
  have hT : 1 ≤ T := hT₀.trans hlarge
  have hTp : 0<T := by linarith only [hT]
  have hw : 1 ≤ w := Real.one_le_rpow hT (by norm_num)
  have hwp : 0<w := by linarith only [hw]
  have hwT : w^24=T := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul hTp.le, show (1:ℝ)/24*(24:ℕ)=1 by norm_num,Real.rpow_one]
  have hMw : M ≤ w := (pow_le_pow_iff_left₀ hM₀.le hwp.le (by decide : (24:ℕ)≠0)).1
    (by rw [hwT]; exact (le_max_left _ _).trans hlarge)
  have hR : R₀ ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hMw)
  have huW : 1/u ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hMw)
  have hwU : U/u ≤ w := by
    have H := (le_max_left _ _).trans ((le_max_left _ _).trans hMw)
    linarith only [H]
  have h1w : 1/w ≤ u := (div_le_iff₀ hwp).2 (by
    have H := (div_le_iff₀ hu).1 huW
    nlinarith only [H])
  have hz : z=w^2 := by
    unfold z w
    rw [← Real.rpow_natCast,← Real.rpow_mul hTp.le]
    norm_num
  have hS : Real.sqrt T=w^12 := by
    rw [← hwT,show w^24=(w^12)^2 by ring,Real.sqrt_sq (by positivity : 0 ≤ w^12)]
  have hL₀ : 4/u^2 ≤ Real.log T := by
    have H := Real.log_le_log (Real.exp_pos (4/u^2)) ((le_max_right _ _).trans hlarge)
    rwa [Real.log_exp] at H
  have hWu : 1/u ≤ W := by
    have hL' := hL₀.trans hL
    have H : (1/u)^2 ≤ W^2 := by
      have ee : W^2=T*q^2/4 := by unfold W; rw [mul_pow,Real.sq_sqrt hTp.le]; ring
      rw [ee]
      have eq : 4/u^2=4*(1/u)^2 := by ring
      rw [eq] at hL'
      linarith only [hL']
    exact (pow_le_pow_iff_left₀ (by positivity) (by unfold W; positivity) (by decide : (2:ℕ)≠0)).1 H
  have hW₁ : 1 ≤ W := ((one_le_div₀ hu).2 hu₁).trans hWu
  have hTq : w^8*q ≤ U := by
    apply (pow_le_pow_iff_left₀ (by positivity) hU (by decide : (3:ℕ)≠0)).1
    rw [mul_pow,← pow_mul,show (8:ℕ)*3=24 by decide,hwT]
    exact hUp
  have hqw : q ≤ u := by
    have HH := (div_le_iff₀ hu).1 hwU
    have H : w ≤ w^8 := by simpa only [pow_one] using (pow_le_pow_right₀ hw (by decide : (1:ℕ)≤8))
    have HH' := mul_le_mul_of_nonneg_right H hu.le
    apply (le_of_mul_le_mul_left · (show 0<w^8 by positivity))
    nlinarith only [HH,HH',hTq]
  have hden (j : ℕ) (hj : 1 ≤ j) : 1/w^j ≤ u :=
    (div_le_div_of_nonneg_left zero_le_one hwp (by
      simpa only [pow_one] using pow_le_pow_right₀ hw hj)).trans h1w
  have fT : 1/T ≤ u := by rw [← hwT]; exact hden 24 (by decide)
  have fz : 1/z ≤ u := by rw [hz]; exact hden 2 (by decide)
  have hW₂ : 1 ≤ W^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hW₁ 2
  have hWinv : 1/W ≤ u := by
    have hWp : 0<W := by linarith only [hW₁]
    apply (div_le_iff₀ hWp).2
    have H := (div_le_iff₀ hu).1 hWu
    nlinarith only [H]
  have hS₀ : 0<Real.sqrt T := Real.sqrt_pos.2 hTp
  have hSq : T*(q/2)^2=W^2 := by unfold W; rw [mul_pow,Real.sq_sqrt hTp.le]
  have hQ : 1/(T*(q/2)^2) ≤ u := by
    rw [hSq]
    refine (div_le_div_of_nonneg_left zero_le_one (by linarith only [hW₁]) ?_).trans hWinv
    have H := mul_le_mul_of_nonneg_left hW₁ (show 0 ≤ W by linarith only [hW₁])
    nlinarith only [H]
  have hTq' : Real.sqrt T ≤ T*(q/2) := by
    have H := mul_le_mul_of_nonneg_left hW₁ (Real.sqrt_nonneg T)
    have e : Real.sqrt T*W=T*(q/2) := by
      unfold W
      rw [← mul_assoc,← pow_two,Real.sq_sqrt hTp.le]
    simpa only [mul_one,e] using H
  have hTq'' : 1/(T*(q/2)) ≤ u := by
    refine (div_le_div_of_nonneg_left zero_le_one hS₀ hTq').trans ?_
    rw [hS]
    exact hden 12 (by decide)
  have hNT : T ≤ N := by
    have H := mul_le_mul_of_nonneg_left hT hTp.le
    nlinarith only [H,hN]
  have hNq : 1/(N*(q/2)) ≤ u :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right hNT (by positivity))).trans hTq''
  have hlog : Real.log T ≤ 24*w := by
    have H := Real.log_le_rpow_div hTp.le (show (0:ℝ)<1/24 by norm_num)
    change Real.log T ≤ w/(1/24) at H
    linarith only [H]
  have hlog' : Real.log T/Real.sqrt T ≤ 24*u := by
    have H := div_le_div_of_nonneg_right hlog hS₀.le
    rw [hS] at H ⊢
    have e : 24*w/w^12=24*(1/w^11) := by field_simp [hwp.ne'] <;> ring
    exact H.trans (e.le.trans (mul_le_mul_of_nonneg_left (hden 11 (by decide)) (by norm_num)))
  have hτ₁ : Real.sqrt T ≤ 5*τ := by linarith only [hτ]
  have hτp : 0<τ := by linarith only [hτ₁,hS₀]
  have hτW : 1 ≤ 5*τ*(q/2) := by
    have H := mul_le_mul_of_nonneg_right hτ₁ (show 0 ≤ q/2 by positivity)
    exact hW₁.trans H
  have hτQ : Real.sqrt T/25 ≤ τ^2*(q/2) := by
    have H := mul_le_mul_of_nonneg_left hτW hτp.le
    linarith only [H,hτ₁]
  have hτQ' : Real.sqrt T/125 ≤ τ^3*(q/2)^2 := by
    have H := pow_le_pow_left₀ zero_le_one hτW 2
    have H' := mul_le_mul_of_nonneg_left H hτp.le
    nlinarith only [H',hτ₁]
  have Mlog (x m : ℝ) (hm : 0< m) (hx : Real.sqrt T/m ≤ x) : Real.log T/x ≤ m*(24*u) := by
    refine (div_le_div_of_nonneg_left (Real.log_nonneg hT) (by positivity) hx).trans ?_
    have e : Real.log T/(Real.sqrt T/m)=m*(Real.log T/Real.sqrt T) := by field_simp [hS₀.ne',hm.ne'] <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlog' hm.le
  refine ⟨hR,h1w,hw,hwT,hz,hS,hWu,hWinv,hqw,fT,fz,hNq,hQ,hTq'',?_,?_,?_⟩
  · exact (Mlog τ 5 (by norm_num) hτ).trans_eq (by ring)
  · exact (Mlog _ 25 (by norm_num) hτQ).trans_eq (by ring)
  · exact (Mlog _ 125 (by norm_num) hτQ').trans_eq (by ring)

#print axioms R43_early_band_elementary_threshold
end StrongMaximalEndpoint
