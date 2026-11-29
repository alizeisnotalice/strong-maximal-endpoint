import StrongMaximal.ChangedActionR36PhaseOscillation
import StrongMaximal.ChangedActionR36DoobEnclosure
import StrongMaximal.ChangedActionPhaseGlobalEnvelope

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 3100000 in
/-- Actual R36 reference action with its exact source and an explicit Jensen
error. The enclosing tilt is positive, but the reference saddle may have
either sign. This does not bound the gain from changing the action. -/
theorem R36_actual_central_reference_jensen (α S₀ B₀ : ℝ) (hα : 0 ≤ α) (hS : 0 ≤ S₀) (hB : 0 ≤ B₀) :
    ∃ C_W C₀ C₁ : ℝ, 0 ≤ C_W ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (a μ θ η ℓ : ℝ) (s : ℕ→ℝ) (n N : ℕ),
      0<N → 0 ≤ a → a≤3 → μ=1+Real.exp (-μ) → |(1-θ)*a|≤3 → θ≤3/64 →
      0 < η → 2*η<1/12 → 8≤n → n+16≤N →
      0 ≤ s (n+16) → s (n+16)≤S₀ → s (n+16) ≤ s (n+17) →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      (96*R41_payoffConst*changedActionMomentConst)^2≤2*((n+16:ℕ):ℝ) →
      ((n+16:ℕ):ℝ)*saddleMean a θ≤((n+17:ℕ):ℝ)*saddleMean a η →
      |saddleMean a 0-ℓ| ≤ B₀*η →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*η^2 →
      5≤((n+16:ℕ):ℝ)*η →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a θ
      let S := tiltedStandardDeviation ((1-θ)*a) 0 t
      let d := 1-θ
      let q := tiltedActionP a θ
      let K := d⁻¹^2+a^2*q*(1-q)
      let F₀ := d*(R41_densityConst 0/S)
      let F₁ := d^2*(R41_densityConst 1/S^2)+|θ| *F₀
      let G₁ := K*(d^2*C₁/(n:ℝ)+|θ| *(d*C₀/Real.sqrt (n:ℝ)))
      let B := |r/T-ℓ|+1/T
      let σ := max 0 θ
      let W := C_W*T*η^3
      let E := 8321*((2+tiltedStandardDeviation a θ t*σ)/R41_zeroTiltFloorConst)*
        (α*(actionP a/8)*(T*F₁*B^2+2*F₀*B+G₁*(R36_harmonic t-1))+|s t| *F₁)
      let H := (R41_densityConst 0/R41_zeroTiltFloorConst)*
        ((σ+2/tiltedStandardDeviation a σ t)/(1-σ))+1/(N:ℝ)
      let L := E+W*H
      let V := R36_correctedReal a ℓ α s N
      let v₁ := (referencePayoff a N (t+1) r).toReal
      (∫ z,V t (r-z) ∂incrementLaw a)+R41_poissonSource a ℓ α s t r ≤
        V (t+1) r+v₁*(Real.exp W/2*L^2*R36_positiveMomentConst) := by
  obtain ⟨CW,hCW,hEnv⟩ := R41_phase_global_envelope α S₀ B₀ hα hS hB
  obtain ⟨C₀,C₁,hC₀,hC₁,hOsc⟩ := R36_actual_phase_weighted_osc
  refine ⟨CW,C₀,C₁,hCW,hC₀,hC₁,?_⟩
  intro a μ θ η ℓ s n N hN ha ha3 hμ hscaled hθ hη hη2 hn ht hs hsS hSmono
    hCut hSkew hErr hLarge hr hDisp hTube hScale t T r S d q K F₀ F₁ G₁ B σ W E H L V v₁
  let phase := R41_actualPhase a ℓ α s N t
  have hθ1 : θ<1 := by linarith
  have hη12 : η≤1/12 := by linarith
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hW : ∀ x≤r, 0≤phase x ∧ phase x≤W := by
    intro x hx
    exact hEnv a ℓ η x s N n hN ha ha3 hη hη2 hn hs hsS hCut hSkew hErr
      (hx.trans hr) hDisp hTube hScale
  obtain ⟨hL,ho⟩ := hOsc a μ θ ℓ α s n N W hN ha hα hμ ha' hscaled hθ (by omega)
    hCut hSkew hErr hW
  have ep : n+13+3=t := by unfold t; omega
  have eq : n+13+4=t+1 := by unfold t; omega
  have hr0 : 0 ≤ r := by unfold r T; positivity [R41_saddleMean_positive a θ ha hθ1]
  have hd := R36_doob_moment_upper_enclosure a μ a η r hN (p:=n+13) (by omega)
    (by simpa only [ep] using ht) ha ha3 hμ ha hη.le hη12
    (by simpa only [ep] using hCut) (by simpa only [ep] using hSkew) (by simpa only [ep] using hErr)
    (by simpa only [ep] using hLarge) hr0 (by exact hr)
  simp only [ep] at hd
  exact R36_reference_Jensen_source_bridge a μ ℓ α s ha hμ hα hN (t:=t) (by unfold t; omega)
    hs (by exact hSmono) r W L (1/16)
    R36_positiveMomentConst hL hW ho hd.1 hd.2

#print axioms R36_actual_central_reference_jensen
end StrongMaximalEndpoint
