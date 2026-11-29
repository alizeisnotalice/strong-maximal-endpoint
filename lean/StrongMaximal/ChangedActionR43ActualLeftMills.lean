import StrongMaximal.ChangedActionR43ActualDeficit

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_finiteDeficit_as_signed_convolution {f : ℝ→ℝ} (hf : Continuous f)
    (h0 : ∀ z<0, f z=0) (N : ℕ) (r : ℝ) :
    R43_finiteDeficitProfile N f r =
      ∫ u : ℝ in Ioi 0,(1-u/(N:ℝ)-Real.exp (-u))*f (r-u) := by
  let A := fun z : ℝ => (1-r/(N:ℝ))*f z
  let B := fun z : ℝ => (1/(N:ℝ))*(z*f z)
  let C := fun z : ℝ => Real.exp (-r)*(Real.exp z*f z)
  have hA : IntegrableOn A (Iic r) :=
    (R43_positive_support_left_integrable hf h0 r).const_mul _
  have hB : IntegrableOn B (Iic r) :=
    (R43_positive_support_left_integrable (continuous_id.mul hf) (fun z hz => by simp [h0 z hz]) r).const_mul _
  have hC : IntegrableOn C (Iic r) :=
    (R43_positive_support_left_integrable (Real.continuous_exp.mul hf) (fun z hz => by simp [h0 z hz]) r).const_mul _
  have hInt : (∫ z : ℝ in Iic r,A z+B z-C z)=
      (∫ z : ℝ in Iic r,A z)+(∫ z : ℝ in Iic r,B z)-(∫ z : ℝ in Iic r,C z) :=
    (integral_sub (hA.add hB) hC).trans (congrArg (fun x : ℝ => x-(∫ z in Iic r,C z)) (integral_add hA hB))
  have hProfile : R43_finiteDeficitProfile N f r=(∫ z : ℝ in Iic r,A z+B z-C z) := by
    rw [hInt]
    unfold R43_finiteDeficitProfile R43_leftPrimitive R36_exponentialBackward A B C
    simp only [integral_const_mul,div_eq_mul_inv,one_mul]
    ring
  let G := fun z : ℝ => A z+B z-C z
  have hEmb : MeasurableEmbedding (fun u : ℝ => r-u) :=
    (Homeomorph.subLeft r).toMeasurableEquiv.measurableEmbedding
  have hp : (fun u : ℝ => r-u) ⁻¹' Iic r=Ici (0:ℝ) := by
    ext u; change r-u≤r ↔ 0≤u
    constructor <;> intro H <;> linarith only [H]
  have h := ((volume:Measure ℝ).measurePreserving_sub_left r).setIntegral_preimage_emb hEmb G (Iic r)
  rw [hp,integral_Ici_eq_integral_Ioi] at h
  rw [hProfile]
  change (∫ z in Iic r,G z)=_
  rw [← h]
  apply integral_congr_ae
  filter_upwards with u
  unfold G A B C
  have hExp : Real.exp (-r)*Real.exp (r-u)=Real.exp (-u) := by
    rw [← Real.exp_add,show -r+(r-u) = -u by ring]
  rw [show Real.exp (-r)*(Real.exp (r-u)*f (r-u))=Real.exp (-u)*f (r-u) by rw [← mul_assoc,hExp]]
  simp only [sub_div,div_eq_mul_inv]
  ring

/-- Exact early-left representation with the actual finite and signed
terminal, at the actual negative saddle; no sign is lost on the far tail. -/
theorem R43_actual_deficit_at_left_saddle (a μ : ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N k : ℕ} (hN : 0<N) (hk : 0<k) {tilt : ℝ} (hTilt : 0<tilt) :
    let t := k+1
    let r := (t:ℝ)*saddleMean a (-tilt)
    1-r/(N:ℝ)+(t:ℝ)*actionMean a/N-(referencePayoff a N t r).toReal =
      (actionMGF a (-tilt) ^ t * weightExp (tilt*r)).toReal*
        (∫ u : ℝ in Ioi 0,R43_signedLeftWeight N tilt u*actualCenteredTiltedDensity a (-tilt) k (-u)) := by
  intro t r
  have ht : 2≤t := by unfold t; omega
  rw [← R43_finiteDeficitProfile_exact a μ ha hμ hN ht r]
  rw [R43_finiteDeficit_as_signed_convolution (R36_density_continuous a ht)
    (fun z hz => (R41_referenceDensity_bounds ha t z).2.2 hz)]
  let H := (actionMGF a (-tilt) ^ t * weightExp (tilt*r)).toReal
  have e (u : ℝ) : R41_referenceDensity a t (r-u)=
      H*Real.exp (-tilt*u)*actualCenteredTiltedDensity a (-tilt) k (-u) := by
    have h0 : R41_referenceDensity a t=R41_physicalDensity a 0 k := by
      cases k with
      | zero => omega
      | succ k => rfl
    rw [h0,R41_physicalDensity_independent a 0 (-tilt) (by norm_num) (by linarith) hk]
    unfold R41_physicalDensity H
    have e0 : r-u-((k+1:ℕ):ℝ)*saddleMean a (-tilt)= -u := by dsimp [r,t]; ring
    have e1 : -(-tilt)*(r-u)=tilt*r+(-tilt*u) := by ring
    rw [e0,e1,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
    rw [show (weightExp (-tilt*u)).toReal=Real.exp (-tilt*u) from
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp_rw [e]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold R43_signedLeftWeight
  ring

#print axioms R43_finiteDeficit_as_signed_convolution
#print axioms R43_actual_deficit_at_left_saddle
end StrongMaximalEndpoint
