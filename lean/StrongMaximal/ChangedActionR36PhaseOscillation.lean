import StrongMaximal.ChangedActionR36PotentialWeighted
import StrongMaximal.ChangedActionR36SignedSlope
import StrongMaximal.ChangedActionR36ActualJensenBridge

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 2700000 in
/-- Spatial phase oscillation on actual reachable states for both signs of
the tilt. Only the bound on the value of the phase itself is a premise. -/
theorem R36_actual_phase_weighted_osc :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (a μ θ ℓ α : ℝ) (s : ℕ→ℝ) (n N : ℕ) (W : ℝ),
      0<N → 0 ≤ a → 0 ≤ α → μ=1+Real.exp (-μ) → |a|≤3 → |(1-θ)*a|≤3 → θ≤3/64 → 0<n →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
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
      let phase := R41_actualPhase a ℓ α s N t
      let E := 8321*((2+tiltedStandardDeviation a θ t*σ)/R41_zeroTiltFloorConst)*
        (α*(actionP a/8)*(T*F₁*B^2+2*F₀*B+G₁*(R36_harmonic t-1))+|s t| *F₁)
      let H := (R41_densityConst 0/R41_zeroTiltFloorConst)*
        ((σ+2/tiltedStandardDeviation a σ t)/(1-σ))+1/(N:ℝ)
      let L := E+W*H
      (∀ x≤r, 0 ≤ phase x ∧ phase x≤W) →
      0 ≤ L ∧ ∀ z, 0 ≤ z → |phase (r-z)-phase r| ≤ L*z*Real.exp ((1/16:ℝ)*z) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hB⟩ := R36_actual_potential_weighted_first
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro a μ θ ℓ α s n N W hN ha hα hμ ha' hscaled hθ hn hCut hSkew hErr t T r S d q K F₀ F₁ G₁ B σ phase E H L hW
  let v := fun x => (referencePayoff a N t x).toReal
  let U := R41_poissonPotential a ℓ α s t
  have ep : n+13+3=t := by unfold t; omega
  obtain ⟨hE,hU⟩ := hB a θ ℓ α s n N hN ha hα ha' hscaled hθ hn hCut hSkew hErr
  have hS' := R36_signed_reachable_slope a μ θ hN (p:=n+13) (by omega) ha ha' hμ hθ
    (by simpa only [ep] using hCut) (by simpa only [ep] using hSkew) (by simpa only [ep] using hErr)
  simp only [ep] at hS'
  obtain ⟨hH,hV⟩ := hS'
  have hW₀ : 0 ≤ W := (hW r le_rfl).1.trans (hW r le_rfl).2
  have hL : 0 ≤ L := add_nonneg hE (mul_nonneg hW₀ hH)
  refine ⟨hL,?_⟩
  intro z hz
  apply R36_phase_osc_from_true_jets a μ ℓ α s ha hμ hN (t:=t) (by unfold t; omega) r z
    (1/16) W E H hz (by norm_num) hW₀ hE hH
  · intro x hx
    obtain ⟨hd,_⟩ := hU (r-x) (sub_nonneg.mpr hx.2)
    change DifferentiableAt ℝ U (r-(r-x)) at hd
    simpa only [sub_sub_cancel] using hd
  · intro x hx
    have hp : 0 < v x := (R36_reference_toReal_finite a hN t x).1
    obtain ⟨h₀,h₁⟩ := hW x hx.2
    change 0 ≤ U x/v x at h₀
    change U x/v x≤W at h₁
    rw [abs_of_nonneg (le_of_not_gt fun hh => (not_le_of_gt (div_neg_of_neg_of_pos hh hp)) h₀)]
    exact (div_le_iff₀ hp).mp h₁
  · intro x hx
    obtain ⟨_,hb⟩ := hU (r-x) (sub_nonneg.mpr hx.2)
    change |deriv U (r-(r-x))|≤E*v r*Real.exp ((r-x)/16) at hb
    simpa only [sub_sub_cancel,div_eq_mul_inv,one_mul,mul_comm] using hb
  · intro x hx
    have h := hV (r-x) (sub_nonneg.mpr hx.2)
    change |deriv v (r-(r-x))| ≤ H*v (r-(r-x))*Real.exp ((r-x)/16) at h
    simpa only [sub_sub_cancel,div_eq_mul_inv,one_mul,mul_comm] using h

#print axioms R36_actual_phase_weighted_osc
end StrongMaximalEndpoint
