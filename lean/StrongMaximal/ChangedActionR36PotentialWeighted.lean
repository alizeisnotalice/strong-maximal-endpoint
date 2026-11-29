import StrongMaximal.ChangedActionR36PotentialReachable
import StrongMaximal.ChangedActionR36QuadraticWeight

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2400000 in
theorem R36_actual_potential_weighted_first :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (a θ ℓ α : ℝ) (s : ℕ→ℝ) (n N : ℕ),
      0<N → 0 ≤ a → 0 ≤ α → |a| ≤ 3 → |(1-θ)*a| ≤ 3 → θ≤3/64 → 0<n →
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
      let U := R41_poissonPotential a ℓ α s t
      let E := 8321*((2+tiltedStandardDeviation a θ t*max 0 θ)/R41_zeroTiltFloorConst)*
        (α*(actionP a/8)*(T*F₁*B^2+2*F₀*B+G₁*(R36_harmonic t-1))+|s t| *F₁)
      0 ≤ E ∧ ∀ w, 0 ≤ w → DifferentiableAt ℝ U (r-w) ∧
        |deriv U (r-w)| ≤  E*(referencePayoff a N t r).toReal*Real.exp (w/16) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hB⟩ := R36_actual_potential_reachable_first
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro a θ ℓ α s n N hN ha hα ha' hscaled hθ hn hCut hSkew hErr t T r S d q K F₀ F₁ G₁ B U E
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  let V := (referencePayoff a N t r).toReal
  let Z := (2+tiltedStandardDeviation a θ t*max 0 θ)/R41_zeroTiltFloorConst
  let P := α*(actionP a/8)
  let H := R36_harmonic t-1
  let A₂ := P*T*F₁
  let A₁ := P*2*F₀
  let A₀ := P*G₁*H+|s t| *F₁
  let C := A₂*B^2+A₁*B+A₀
  have ht : θ<1 := by linarith
  have hp : 0 ≤ P := by unfold P; positivity [actionP_pos a]
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hS' : 0 < tiltedStandardDeviation a θ t := tiltedStandardDeviation_pos a θ (by unfold t; omega) ht
  have hd : 0 < d := sub_pos.mpr ht
  have hF₀ : 0 ≤ F₀ := by unfold F₀ R41_densityConst; positivity [Real.pi_pos]
  have hF₁ : 0 ≤ F₁ := by unfold F₁ R41_densityConst; positivity [Real.pi_pos]
  have hG₁ : 0 ≤ G₁ := by
    have hq : 0 ≤ q := tiltedActionP_nonneg a θ
    have hq' : 0 ≤ 1-q := sub_nonneg.mpr (tiltedActionP_le_one a θ)
    have hK : 0 ≤ K := by unfold K; positivity
    unfold G₁
    positivity
  have hH : 0 ≤ H := (R41_R36_harmonic_bounds t (by unfold t; omega)).1
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hA₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have hA₂ : 0 ≤ A₂ := by unfold A₂; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hV : 0 < V := (R36_reference_toReal_finite a hN t r).1
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := by unfold Z; positivity [R41_zeroTiltFloorConst_pos]
  have e : E=8321*Z*C := by unfold E Z C A₂ A₁ A₀ P H; ring
  refine ⟨by rw [e]; positivity,?_⟩
  have ep : n+13+3=t := by unfold t; omega
  have hb := R36_central_saddle_prefactor_relative a θ hN (p:=n+13) (by omega) ha' (by linarith)
    (by simpa only [ep] using hCut) (by simpa only [ep] using hSkew) (by simpa only [ep] using hErr)
  simp only [ep] at hb
  have hAV : A≤Z*V := (div_le_iff₀ hV).mp hb
  intro w hw
  obtain ⟨hD,h⟩ := hB a θ ℓ α s n w ha hα hscaled ht hn hw
  refine ⟨hD,h.trans ?_⟩
  let X := |r/T-ℓ|+w/T
  have hW := R36_reachable_quadratic_weight hT (abs_nonneg (r/T-ℓ)) hw hθ hA₀ hA₁ hA₂
  change Real.exp (θ*w)*(A₂*X^2+A₁*X+A₀) ≤ (8321*C)*Real.exp (w/16) at hW
  calc
    _ = A*(Real.exp (θ*w)*(A₂*X^2+A₁*X+A₀)) := by unfold A₂ A₁ A₀ H P; ring
    _ ≤ A*((8321*C)*Real.exp (w/16)) := mul_le_mul_of_nonneg_left hW hA
    _ ≤ (Z*V)*((8321*C)*Real.exp (w/16)) := mul_le_mul_of_nonneg_right hAV (by positivity)
    _ = _ := by rw [e]; ring

#print axioms R36_actual_potential_weighted_first
end StrongMaximalEndpoint
