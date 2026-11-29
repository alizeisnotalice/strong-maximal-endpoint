import StrongMaximal.ChangedActionR43EarlyMillsPhysical
import StrongMaximal.ChangedActionR36SignedLaplace

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

/-- At a fixed negative tilt, both the shifted physical density and the finite
signed deficit share the same exponential factor. No derivative of the tilt
or positivity of the signed weight is used. -/
theorem R43_fixed_left_tilt_displacement (a μ wtilt x : ℝ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hwtilt : 0<wtilt)
    {N k : ℕ} (hN : 0<N) (hk : 0<k) :
    let t := k+1
    let r := (t:ℝ)*saddleMean a (-wtilt)
    let A := (actionMGF a (-wtilt)^t*weightExp (wtilt*r)).toReal
    let g := actualCenteredTiltedDensity a (-wtilt) k
    R41_referenceDensity a t (r+x)=A*Real.exp (wtilt*x)*g x ∧
    R43_trueDeficit a N t (r+x)=
      (A*Real.exp (wtilt*x))*(∫ u : ℝ in Ioi 0,R43_signedLeftWeight N wtilt u*g (x-u)) := by
  intro t r A g
  have hθ : -wtilt<1 := by linarith only [hwtilt]
  have ht : 2≤t := by unfold t; omega
  have hd (v : ℝ) : R41_referenceDensity a t (r+v)=A*Real.exp (wtilt*v)*g v := by
    have h := R36_actual_density_shift_signed a (-wtilt) hk hθ (-v)
    change R41_referenceDensity a t (r-(-v))=
      (actionMGF a (-wtilt)^t*weightExp (-(-wtilt)*r)).toReal*Real.exp ((-wtilt)*(-v))*g (-(-v)) at h
    simpa only [sub_neg_eq_add,neg_neg,neg_mul_neg,A] using h
  refine ⟨hd x,?_⟩
  change 1-(r+x)/(N:ℝ)+(t:ℝ)*actionMean a/N-(referencePayoff a N t (r+x)).toReal=_
  rw [← R43_finiteDeficitProfile_exact a μ ha hμ hN ht (r+x)]
  rw [R43_finiteDeficit_as_signed_convolution (R36_density_continuous a ht)
    (fun z hz => (R41_referenceDensity_bounds ha t z).2.2 hz)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [show r+x-u=r+(x-u) by ring,hd,show wtilt*(x-u)=wtilt*x+(-wtilt*u) by ring,Real.exp_add]
  unfold R43_signedLeftWeight
  ring

/-- Product identity that survives even where the shifted density vanishes. -/
theorem R43_fixed_left_tilt_product (a μ wtilt x : ℝ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hwtilt : 0<wtilt)
    {N k : ℕ} (hN : 0<N) (hk : 0<k) :
    let t := k+1
    let r := (t:ℝ)*saddleMean a (-wtilt)
    let g := actualCenteredTiltedDensity a (-wtilt) k
    R43_trueDeficit a N t (r+x)*g x=
      R41_referenceDensity a t (r+x)*
        (∫ u : ℝ in Ioi 0,R43_signedLeftWeight N wtilt u*g (x-u)) := by
  intro t r g
  obtain ⟨hf,hA⟩ := R43_fixed_left_tilt_displacement a μ wtilt x ha hμ hwtilt hN hk
  rw [hf,hA]
  ring

#print axioms R43_fixed_left_tilt_displacement
#print axioms R43_fixed_left_tilt_product
end StrongMaximalEndpoint
