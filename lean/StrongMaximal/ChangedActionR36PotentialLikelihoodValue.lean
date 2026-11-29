import StrongMaximal.ChangedActionR36PhysicalAuxJet
import StrongMaximal.ChangedActionR36SignedMainJet
import StrongMaximal.ChangedActionR36QuadraticWeight

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2200000 in
theorem R36_actual_potential_weighted_likelihood_value :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (a θ ℓ α : ℝ) (s : ℕ→ℝ) (n : ℕ),
      0 ≤ a → 0 ≤ α → |(1-θ)*a|≤3 → θ≤3/64 → 0<n →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a θ
      let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
      let S := tiltedStandardDeviation ((1-θ)*a) 0 t
      let d := 1-θ
      let q := tiltedActionP a θ
      let F₀ := d*(R41_densityConst 0/S)
      let G₀ := (d⁻¹^2+a^2*q*(1-q))*(d*C₀/Real.sqrt (n:ℝ))
      let B := |r/T-ℓ|+1/T
      let E := 8321*(α*(actionP a/8)*(T*F₀*B^2+G₀*(R36_harmonic t-1))+|s t| *F₀)
      let U := R41_poissonPotential a ℓ α s t
      0 ≤ E ∧ ∀ w, 0 ≤ w → |U (r-w)| ≤ E*A*Real.exp (w/16) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hAux⟩ := R36_physical_auxiliary_jet
  refine ⟨C₀,hC₀,?_⟩
  intro a θ ℓ α s n ha hα hscaled hθ hn t T r A S d q F₀ G₀ B E U
  let P := α*(actionP a/8)
  let H := R36_harmonic t-1
  let A₂ := P*T*F₀
  let A₀ := P*G₀*H+|s t| *F₀
  have ht : θ<1 := by linarith
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hd : 0 < d := sub_pos.mpr ht
  have hP : 0≤P := by unfold P; positivity [actionP_pos a]
  have hF₀ : 0 ≤ F₀ := by unfold F₀ R41_densityConst; positivity
  have hG₀ : 0 ≤ G₀ := by
    have hq : 0≤q := tiltedActionP_nonneg a θ
    have hq' : 0≤1-q := sub_nonneg.mpr (tiltedActionP_le_one a θ)
    unfold G₀
    positivity
  have hH : 0≤H := (R41_R36_harmonic_bounds t (by unfold t; omega)).1
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have hA₂ : 0≤A₂ := by unfold A₂; positivity
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hE : E=8321*(A₂*B^2+0*B+A₀) := by unfold E A₂ A₀ P H; ring
  refine ⟨by rw [hE]; positivity,?_⟩
  intro w hw
  let x := r-w
  let M := A*Real.exp (θ*w)
  let y := x/T-ℓ
  let X := |r/T-ℓ|+w/T
  let f := R41_referenceDensity a t
  let g := R36_actualPairFullDensity a (n+13)
  have hM : 0≤M := mul_nonneg hA (Real.exp_nonneg _)
  have h₀ := R36_signed_shifted_density_value a θ (p:=n+13) (by omega) hscaled ht w
  have et : n+13+3=t := by unfold t; omega
  simp only [et] at h₀
  change |f x|≤M*F₀ at h₀
  have h₁ := (hAux a θ (-w) n hscaled ht hn).1
  change |g (r+(-w))|≤(A*Real.exp (-θ*(-w)))*(d⁻¹^2+a^2*q*(1-q))*(d*C₀/Real.sqrt (n:ℝ)) at h₁
  rw [show r+(-w)=x by unfold x; ring,show -θ*(-w)=θ*w by ring] at h₁
  have hg : |g x|≤M*G₀ := h₁.trans_eq (by unfold M G₀; ring)
  have hy : |y|≤X := by
    have e : y=(r/T-ℓ)-w/T := by unfold y x; rw [sub_div]; ring
    rw [e]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (div_nonneg hw hT.le)])
  have hy₂ : y^2≤X^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hU : U x=P*(T*(f x*y^2)+g x*H)+s t*f x := by
    unfold U R41_poissonPotential
    rw [show R41_poisson a ℓ t x=R36_closedPoisson a ℓ (n+13) x from R36_poisson_closed_pointwise ha ℓ _ x]
    simp only [R36_closedPoisson,et]
    unfold P H y T f g
    ring
  have hU' : |U x|≤M*(A₂*X^2+0*X+A₀) := by
    rw [hU]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul P,abs_of_nonneg hP,abs_mul (s t)]
    have h1 := abs_add_le (T*(f x*y^2)) (g x*H)
    rw [abs_mul T,abs_of_nonneg hT.le,abs_mul (f x),abs_of_nonneg (sq_nonneg y),
      abs_mul (g x),abs_of_nonneg hH] at h1
    have h2 := mul_le_mul h₀ hy₂ (sq_nonneg _) (mul_nonneg hM hF₀)
    have h3 := mul_le_mul_of_nonneg_right hg hH
    have L := add_le_add (mul_le_mul_of_nonneg_left
      (h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hT.le) h3)) hP)
      (mul_le_mul_of_nonneg_left h₀ (abs_nonneg (s t)))
    exact L.trans_eq (by unfold A₂ A₀; ring)
  have H := R36_reachable_quadratic_weight hT (abs_nonneg (r/T-ℓ)) hw hθ hA₀ (show (0:ℝ)≤0 from le_rfl) hA₂
  change Real.exp (θ*w)*(A₂*X^2+0*X+A₀)≤(8321*(A₂*B^2+0*B+A₀))*Real.exp (w/16) at H
  refine hU'.trans ?_
  unfold M
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left H hA).trans_eq (by rw [hE]; ring)

#print axioms R36_actual_potential_weighted_likelihood_value
end StrongMaximalEndpoint
