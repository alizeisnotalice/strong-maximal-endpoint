import StrongMaximal.ChangedActionPoissonAuxInversion

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory

theorem R41_actualCenteredDensity_mixed (a θ : ℝ) {k : ℕ} (hk : 0 < k)
    (hθ : θ < 1) (x : ℝ) :
    actualCenteredTiltedDensity a θ k x =
      R41_auxPhysicalDensity a θ k (k+1) (k+1) 0 x := by
  let s := tiltedStandardDeviation a θ (k+1)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ
  unfold actualCenteredTiltedDensity actualTiltedStandardizedDensity tiltedScaleRateOne
    tiltedCenterRateOne R41_auxPhysicalDensity
  change s⁻¹*((1-θ)*s*gammaConvolvedDensity k (tiltedBernoulliSumRateOne a θ (k+1))
      ((1-θ)*s*(x/s)+(1-θ)*((k+1:ℕ):ℝ)*saddleMean a θ)) = _
  rw [R36_gammaConvolved_eq_finite a θ hk]
  have e : (1-θ)*s*(x/s)+(1-θ)*((k+1:ℕ):ℝ)*saddleMean a θ =
      (1-θ)*(x-0+((k+1:ℕ):ℝ)*saddleMean a θ) := by field_simp; ring
  rw [e]
  field_simp

/-- Exact physical centered density expression for the real auxiliary ratio
in R36, exposing the two auxiliary functions needed in the R41 derivative budget. -/
theorem R41_auxiliary_ratio_physical (a θ : ℝ) (n : ℕ) (hθ : θ < 1)
    (hr : 0 < ((n+3:ℕ):ℝ)*saddleMean a θ) :
    let r := ((n+3:ℕ):ℝ)*saddleMean a θ
    let f := actualCenteredTiltedDensity a θ (n+2) 0
    R36_actualPairFullDensity a n r / R41_referenceDensity a (n+3) r =
      (1-θ)⁻¹^2*(R41_auxPhysicalDensity a θ (n+4) (n+3) (n+3) 0 0/f) +
      a^2*tiltedActionP a θ*(1-tiltedActionP a θ)*
        (R41_auxPhysicalDensity a θ (n+2) (n+1) (n+3) a 0/f) := by
  let r := ((n+3:ℕ):ℝ)*saddleMean a θ
  let s := 1-θ
  let q := tiltedActionP a θ
  let T := fun j k x => R36_mixedDensity j k (s*a) q (s*x)
  have hs : 0 < s := sub_pos.mpr hθ
  have e0 : actualCenteredTiltedDensity a θ (n+2) 0 = s*T (n+2) (n+3) r := by
    rw [R41_actualCenteredDensity_mixed a θ (by omega) hθ]
    simp only [R41_auxPhysicalDensity,T,r,s,q,sub_zero,zero_add,show n+2+1=n+3 by omega]
  have e1 : R41_auxPhysicalDensity a θ (n+4) (n+3) (n+3) 0 0 = s*T (n+4) (n+3) r := by
    simp only [R41_auxPhysicalDensity,T,r,s,q,sub_zero,zero_add]
  have e2 : R41_auxPhysicalDensity a θ (n+2) (n+1) (n+3) a 0 = s*T (n+2) (n+1) (r-a) := by
    unfold R41_auxPhysicalDensity T r s q
    congr 3
    ring
  change R36_actualPairFullDensity a n r / R41_referenceDensity a (n+3) r = _
  rw [R36_auxiliary_ratio_common_tilt a hθ n hr,e0,e1,e2]
  change s⁻¹^2*(T (n+4) (n+3) r / T (n+2) (n+3) r) +
    a^2*q*(1-q)*(T (n+2) (n+1) (r-a) / T (n+2) (n+3) r) =
      s⁻¹^2*(s*T (n+4) (n+3) r / (s*T (n+2) (n+3) r)) +
      a^2*q*(1-q)*(s*T (n+2) (n+1) (r-a) / (s*T (n+2) (n+3) r))
  rw [mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne']

#print axioms R41_actualCenteredDensity_mixed
#print axioms R41_auxiliary_ratio_physical
end StrongMaximalEndpoint
