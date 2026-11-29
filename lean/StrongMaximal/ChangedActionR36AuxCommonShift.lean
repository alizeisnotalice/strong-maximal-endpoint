import StrongMaximal.ChangedActionPoissonAuxRatio
import StrongMaximal.ChangedActionR36AuxSpatialDerivative

namespace StrongMaximalEndpoint

/-- The actual auxiliary density with one common tilt, before dividing by the
main density. Valid even at points where the main density vanishes. -/
theorem R36_auxiliary_common_tilt_shifted (a θ : ℝ) (hθ : θ<1)
    (n : ℕ) (x : ℝ) :
    let t := n+3
    let y := (t:ℝ)*saddleMean a θ
    let s := 1-θ
    let q := tiltedActionP a θ
    let B := R36_bernoulliNormalizer a θ
    R36_actualPairFullDensity a n (y+x) =
      (B/s)^t*Real.exp (-θ*(y+x))*
       (s⁻¹^2*R41_auxPhysicalDensity a θ (n+4) (n+3) t 0 x+
        a^2*q*(1-q)*R41_auxPhysicalDensity a θ (n+2) (n+1) t a x) := by
  intro t y s q B
  let r := y+x
  let p := actionP a
  let E := Real.exp (θ*r)
  let U := B^(n+3)/(s^(n+2)*E)
  let T := fun j k x => R36_mixedDensity j k (s*a) q (s*x)
  have hs : 0 < s := sub_pos.mpr hθ
  have hE : 0 < E := Real.exp_pos _
  have e1 : R36_mixedDensity (n+4) (n+3) a p r = U*s⁻¹^2*T (n+4) (n+3) r := by
    rw [R36_mixedDensity_untwist a hθ (n+4) (n+3) r]
    apply congrArg (fun u : ℝ => u*T (n+4) (n+3) r)
    change B^(n+3)/(s^(n+4)*E) = B^(n+3)/(s^(n+2)*E)*s⁻¹^2
    rw [show n+4=n+2+2 by omega, pow_add]
    field_simp [hs.ne',hE.ne']
    rw [pow_add s (n+2) 2]; ring
  have e2 : p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a) =
      U*(q*(1-q))*T (n+2) (n+1) (r-a) := by
    rw [R36_mixedDensity_untwist a hθ (n+2) (n+1) (r-a)]
    change p*(1-p)*(B^(n+1)/(s^(n+2)*Real.exp (θ*(r-a)))*T _ _ _) = _
    rw [show θ*(r-a)=θ*r-θ*a by ring, Real.exp_sub]
    have he : 0 < Real.exp (θ*a) := Real.exp_pos _
    have hmul : B^2*(q*(1-q)) = p*(1-p)*Real.exp (θ*a) :=
      R36_commonTilt_bern_pair a θ
    calc
      _ = (B^(n+1)/(s^(n+2)*E))*(p*(1-p)*Real.exp (θ*a))*T _ _ _ := by
        change p*(1-p)*(B^(n+1)/(s^(n+2)*(E/Real.exp (θ*a)))*T _ _ _) = _
        field_simp [hs.ne',hE.ne',he.ne']
        <;> ring
      _ = _ := by
        rw [← hmul]
        unfold U
        rw [show n+3=n+1+2 by omega,pow_add]
        ring
  have h₁ : R41_auxPhysicalDensity a θ (n+4) (n+3) t 0 x = s*T (n+4) (n+3) r := by
    unfold R41_auxPhysicalDensity T
    change s*R36_mixedDensity _ _ (s*a) q (s*(x-0+y))=_
    rw [show x-0+y=r by unfold r; ring]
  have h₂ : R41_auxPhysicalDensity a θ (n+2) (n+1) t a x = s*T (n+2) (n+1) (r-a) := by
    unfold R41_auxPhysicalDensity T
    change s*R36_mixedDensity _ _ (s*a) q (s*(x-a+y))=_
    rw [show x-a+y=r-a by unfold r; ring]
  have hU : (B/s)^t*Real.exp (-θ*r)*s=U := by
    rw [show -θ*r= -(θ*r) by ring,Real.exp_neg]
    change (B/s)^(n+3)*E⁻¹*s = B^(n+3)/(s^(n+2)*E)
    rw [div_pow,show n+3=n+2+1 by omega,pow_succ s (n+2)]
    field_simp [hs.ne',hE.ne']
  change R36_actualPairFullDensity a n r = _
  unfold R36_actualPairFullDensity
  change R36_mixedDensity (n+4) (n+3) a p r+
      a^2*p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a) = _
  rw [h₁,h₂,e1]
  have hE₂ : a^2*p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a)=
      a^2*U*(q*(1-q))*T (n+2) (n+1) (r-a) := by
    calc
      _ = a^2*(p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a)) := by ring
      _ = _ := by rw [e2]; ring
  rw [hE₂]
  change _ = (B/s)^t*Real.exp (-θ*r)*_
  rw [← hU]
  ring

#print axioms R36_auxiliary_common_tilt_shifted
end StrongMaximalEndpoint
