import StrongMaximal.ChangedActionR44AuxiliaryGammaMeasure
import StrongMaximal.ChangedActionR43AdjacentDensityLaw
import StrongMaximal.ChangedActionR43SignedDensityJets
import StrongMaximal.ChangedActionPoissonAuxDensity

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

set_option maxHeartbeats 3600000 in
theorem R44_actual_auxiliary_common_gamma_density (a q b : ℝ) (n t : ℕ)
    (hq : 0 ≤ q) (hq' : q ≤ 1/12) (ha : |(1+q)*a| ≤ 3) :
    let θ := -q
    let D := b+((n+16:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ
    let g := actualCenteredTiltedDensity a θ (n+15)
    ∀ x : ℝ, R41_auxPhysicalDensity a θ (n+17) (n+16) t b x=
      ∫ z,g (x-((1-θ)⁻¹*z+D)) ∂gammaMeasure (2:ℝ) 1 := by
  intro θ D g
  let γ := gammaMeasure (2:ℝ) 1
  let G := R41_auxPhysicalDensity a θ (n+17) (n+16) t b
  let X := fun z : ℝ => -((1-θ)⁻¹*z+D)
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  haveI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hG : Continuous G := R41_auxPhysicalDensity_continuous a θ _ _ _ _
  have hg : Continuous g := R41_actualCenteredDensity_continuous a θ (by omega)
  have hG₀ : ∀ x, 0≤G x := R41_auxPhysicalDensity_nonneg a θ hθ _ _ _ _
  have hg₀ : ∀ x, 0≤g x := by intro x; exact R41_actualCenteredDensity_nonneg a θ (n+15) hθ x
  have hLaw : (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x))=
      (γ.prod ((volume:Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y)))).map
        (fun z : ℝ×ℝ => z.2-X z.1) := by
    let ν := centeredTiltedSum a θ (n+16)
    let Jmap := (fun z : ℝ×ℝ => z.2-X z.1)
    let aux := (R41_rateOneAux a θ (n+17) (n+16)).map (R41_auxAffine a θ t b)
    let Gvol := (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x))
    let gvol := (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (g x))
    change Gvol=(γ.prod gvol).map Jmap
    have hJ : aux=(γ.prod ν).map Jmap := by
      have J := R44_auxiliary_common_gamma_law a θ b (n+15) t hθ
      simpa only [aux,γ,ν,Jmap,X,D,show n+15+1=n+16 by omega,show n+15+2=n+17 by omega] using J
    have hAux : aux=Gvol := R41_auxPhysicalDensity_law a θ hθ (j:=n+17) (by omega) (n+16) t b
    have hgvol : ν=gvol := by
      have K := centeredTiltedSum_actual_density a θ (k:=n+15) (by omega) hθ
      simpa only [ν,gvol,g,show n+15+1=n+16 by omega] using K
    exact hAux.symm.trans (hJ.trans (congrArg (fun m => (γ.prod m).map Jmap) hgvol))
  let B := 32*R41_densityConst 0/Real.sqrt ((n+16:ℕ):ℝ)
  have hB (x : ℝ) : |g x| ≤ B := by
    have H := (R43_signed_spatial_density_jets a q n hq hq' ha).2 0 (by decide) x
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using H
  intro x
  have H := R43_shifted_measure_density_pointwise γ g G X hg hG (by unfold X; fun_prop)
    hg₀ hG₀ B hB hLaw x
  have e (z : ℝ) : x+X z=x-((1-θ)⁻¹*z+D) := by unfold X; ring
  simpa only [e] using H

#print axioms R44_actual_auxiliary_common_gamma_density
end StrongMaximalEndpoint
