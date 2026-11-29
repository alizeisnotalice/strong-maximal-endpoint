import StrongMaximal.ChangedActionR43EarlyMillsEstimate
import StrongMaximal.ChangedActionR43EarlyExactTime

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- Order 1/(t tilt²) Mills relative error for the true finite-N affine
deficit at the negative saddle, with the signed mass in the denominator. -/
theorem R43_earlyMills_physical (a μ tilt : ℝ) (n N : ℕ) (hN : 0<N)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hθ : 0<tilt) (hSmall : tilt≤1/12) (hA : |(1+tilt)*a|≤3)
    (hGate : 2*(1+tilt)≤(N:ℝ)*tilt)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-tilt)
    |R43_trueDeficit a N t r/(R43_signedLeftMass N tilt*R41_referenceDensity a t r)-1| ≤
      R43_earlyMillsConst/((t:ℝ)*tilt^2) := by
  intro t r
  let g := actualCenteredTiltedDensity a (-tilt) (n+15)
  let H := (actionMGF a (-tilt) ^ t * weightExp (tilt*r)).toReal
  let M := R43_signedLeftMass N tilt
  let J := ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N tilt u*g (-u)
  have ht : -tilt<1 := by linarith
  have hP : 0<H := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-tilt) ht).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-tilt) ht)) (weightExp_ne_top _))
  have hDef : R43_trueDeficit a N t r=H*J := by
    have eq := R43_actual_deficit_at_left_saddle a μ ha hμ hN (k:=n+15) (by omega) hθ
    simpa only [show n+15+1=n+16 by omega,t,r,H,J,R43_trueDeficit,g] using eq
  have hd : R41_referenceDensity a t r=H*g 0 := by
    have h0 : R41_referenceDensity a t=R41_physicalDensity a 0 (n+15) := rfl
    rw [h0,R41_physicalDensity_independent a 0 (-tilt) (by norm_num) ht (by omega)]
    unfold R41_physicalDensity H g
    rw [show r-((n+15+1:ℕ):ℝ)*saddleMean a (-tilt)=0 by
      dsimp only [r,t,show n+15+1=n+16 by omega]; ring,neg_neg]
  rw [hDef,hd,show R43_signedLeftMass N tilt*(H*g 0)=H*(M*g 0) by unfold M; ring]
  rw [mul_div_mul_left _ _ hP.ne']
  exact R43_earlyMills_relative a tilt n N hN hθ hSmall hA hGate hCut hSkew hErr

#print axioms R43_earlyMills_physical
end StrongMaximalEndpoint
