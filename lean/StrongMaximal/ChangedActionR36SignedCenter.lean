import StrongMaximal.ChangedActionR43EarlyMillsEstimate
import StrongMaximal.ChangedActionR43PhysicalLaplace

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

set_option maxHeartbeats 2400000 in
theorem R36_both_signed_centered_bounds (a tilt : ℝ) (n : ℕ)
    (hSmall : |tilt|≤1/12) (hA : |(1-tilt)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let T := ((n+16:ℕ):ℝ)
    let g := actualCenteredTiltedDensity a tilt (n+15)
    ContDiff ℝ 2 g ∧ halfNormalFloor/56/Real.sqrt T≤g 0 ∧
      |deriv g 0|≤(2*R41_centerConst 1)/(T*Real.sqrt T) ∧
      ∀ u, |iteratedDeriv 2 g u|≤(2*R41_densityConst 2)/(T*Real.sqrt T) := by
  intro T g
  let b := (1-tilt)*a
  let G := actualCenteredTiltedDensity b 0 (n+15)
  let S := tiltedStandardDeviation b 0 (n+16)
  let U := Real.sqrt T
  have hBoth := abs_le.mp hSmall
  have hη : tilt<1 := by linarith only [hBoth.2]
  have hT : 0<T := by unfold T; positivity
  have hU : 0<U := Real.sqrt_pos.mpr hT
  have hS : 0<S := tiltedStandardDeviation_pos b 0 (by omega) (by norm_num)
  have hTS : T≤S^2 := by
    unfold S
    rw [tiltedStd_sq b 0 (n+16) (by norm_num)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le b 0 le_rfl (by norm_num)) hT.le
  have hU2 : U^2=T := Real.sq_sqrt hT.le
  have hUS : U≤S := by nlinarith only [hU2,hTS,hU.le,hS.le]
  have hGap : T*U≤S^3 := by
    have H := mul_le_mul hTS hUS hU.le (sq_nonneg S)
    nlinarith only [H]
  have hb : |b|≤3 := hA
  have hK : ContDiff ℝ 2 G := by
    have H := (actualCenteredTiltedDensity_higher_bound b 0 (n+13) 2 (by omega)
      hb le_rfl (by norm_num)).1
    simpa only [Nat.cast_ofNat,G,show n+13+2=n+15 by omega] using H
  have hRes := R43_signed_centered_smooth a tilt (k:=n+15) (j:=2)
    (by omega) hη (by simpa only [Nat.cast_ofNat,Nat.cast_one,G,b] using hK)
  refine ⟨hRes,?_,?_,?_⟩
  · have hF := R41_actual_center_floor b 0 (n+2) hb le_rfl (by norm_num) (by omega)
      (by rwa [show n+2+14=n+16 by omega]) (by rwa [show n+2+14=n+16 by omega])
      (by rwa [show n+2+14=n+16 by omega])
    change halfNormalFloor/28/Real.sqrt ((n+2:ℕ):ℝ)≤G 0 at hF
    have hU' : Real.sqrt ((n+2:ℕ):ℝ)≤U := Real.sqrt_le_sqrt (by
      unfold T; exact_mod_cast (show n+2≤n+16 by omega))
    have hm : halfNormalFloor/28/U≤G 0 :=
      (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) (by positivity) hU').trans hF
    unfold g
    rw [R43_signed_centered_density_rescale a tilt 0 (by omega) hη,mul_zero]
    change _≤(1-tilt)*G 0
    have hG0 : 0≤G 0 := (by positivity [halfNormalFloor_pos] : 0≤halfNormalFloor/28/U).trans hm
    have hs : (1/2:ℝ)≤1-tilt := by linarith only [hBoth.2]
    have hh := mul_le_mul_of_nonneg_right hs hG0
    have h := mul_le_mul_of_nonneg_left hm (by norm_num : 0≤(1/2:ℝ))
    exact (le_of_eq (by ring : halfNormalFloor/56/U=(1/2:ℝ)*(halfNormalFloor/28/U))).trans (h.trans hh)
  · unfold g
    rw [← iteratedDeriv_one,R43_signed_centered_deriv_rescale a tilt 0 (by omega) hη
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,G,b] using hK.of_le (by norm_num : (1:WithTop ℕ∞)≤2)),
      mul_zero,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hη.le) _)]
    have HH := R41_density_odd b 0 (p:=n+13) (by omega) hb le_rfl (by norm_num) 1 (Or.inl rfl)
    change |iteratedDeriv 1 G 0|≤R41_centerConst 1/S^3 at HH
    have hB : (1-tilt)^(1+1)≤2 := by
      have H := pow_le_pow_left₀ (sub_nonneg.mpr hη.le)
        (show 1-tilt≤13/12 by linarith only [hBoth.1]) 2
      norm_num at H ⊢
      linarith only [H]
    have hC : 0≤R41_centerConst 1 := by unfold R41_centerConst; positivity [Real.pi_pos]
    have hC' := (div_le_div_of_nonneg_left hC (show 0<T*U by positivity) hGap)
    calc
      _ ≤ 2*(R41_centerConst 1/S^3) := mul_le_mul hB HH (abs_nonneg _) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC' (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · intro x
    unfold g
    rw [R43_signed_centered_deriv_rescale a tilt x (by omega) hη
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,G,b] using hK),
      abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hη.le) _)]
    have HH := R41_density_uniform b 0 (p:=n+13) (by omega) hb le_rfl (by norm_num) 2 (by norm_num) ((1-tilt)*x)
    change |iteratedDeriv 2 G ((1-tilt)*x)|≤R41_densityConst 2/S^3 at HH
    have hB : (1-tilt)^(2+1)≤2 := by
      have H := pow_le_pow_left₀ (sub_nonneg.mpr hη.le)
        (show 1-tilt≤13/12 by linarith only [hBoth.1]) 3
      norm_num at H ⊢
      linarith only [H]
    have hC : 0≤R41_densityConst 2 := by unfold R41_densityConst; positivity [Real.pi_pos]
    have hC' := div_le_div_of_nonneg_left hC (show 0<T*U by positivity) hGap
    calc
      _ ≤ 2*(R41_densityConst 2/S^3) := mul_le_mul hB HH (abs_nonneg _) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC' (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

#print axioms R36_both_signed_centered_bounds
end StrongMaximalEndpoint
