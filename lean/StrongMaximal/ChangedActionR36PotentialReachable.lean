import StrongMaximal.ChangedActionR36PotentialDerivative
import StrongMaximal.ChangedActionR36PhysicalAuxJet
import StrongMaximal.ChangedActionR36LeftSaddle

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2600000 in
/-- First spatial derivative of the true corrected potential on every reachable
left translation, at a fixed signed saddle. Quantifies the whole polynomial
budget before absorption by a slightly larger exponential weight. -/
theorem R36_actual_potential_reachable_first :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (a θ ℓ α : ℝ) (s : ℕ→ℝ) (n : ℕ) (w : ℝ),
      0 ≤ a → 0 ≤ α → |(1-θ)*a| ≤ 3 → θ<1 → 0<n → 0 ≤ w →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a θ
      let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
      let S := tiltedStandardDeviation ((1-θ)*a) 0 t
      let d := 1-θ
      let q := tiltedActionP a θ
      let K := d⁻¹^2+a^2*q*(1-q)
      let F₀ := d*(R41_densityConst 0/S)
      let F₁ := d^2*(R41_densityConst 1/S^2)+|θ| *F₀
      let G₁ := K*(d^2*C₁/(n:ℝ)+|θ| *(d*C₀/Real.sqrt (n:ℝ)))
      let B := |r/T-ℓ|+w/T
      let U := R41_poissonPotential a ℓ α s t
      DifferentiableAt ℝ U (r-w) ∧
        |deriv U (r-w)| ≤ A*Real.exp (θ*w)*
          (α*(actionP a/8)*(T*F₁*B^2+2*F₀*B+G₁*(R36_harmonic t-1))+|s t| *F₁) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hG⟩ := R36_physical_auxiliary_jet
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro a θ ℓ α s n w ha hα ha' hθ hn hw t T r A S d q K F₀ F₁ G₁ B U
  let p := n+13
  let f := R41_referenceDensity a t
  let x := r-w
  let g := R36_actualPairFullDensity a p
  let H := R36_harmonic t-1
  let P := α*(actionP a/8)
  let M := A*Real.exp (θ*w)
  let Q := x/T-ℓ
  have hP : 0 ≤ P := by unfold P; positivity [actionP_pos a]
  have hM : 0 ≤ M := mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hd : 0 < d := sub_pos.mpr hθ
  have hF₀ : 0 ≤ F₀ := by unfold F₀ R41_densityConst; positivity [Real.pi_pos]
  have hF₁ : 0 ≤ F₁ := by unfold F₁ R41_densityConst; positivity [Real.pi_pos]
  have hH : 0 ≤ H := (R41_R36_harmonic_bounds t (by unfold t; omega)).1
  obtain ⟨hf,hf₁⟩ := R36_signed_shifted_density_derivative a θ (p:=p) (by unfold p; omega) ha' hθ w
  have hFval := R36_signed_shifted_density_value a θ (p:=p) (by unfold p; omega) ha' hθ w
  have ep : p+3=t := by unfold p t; omega
  simp only [ep] at hf hf₁ hFval
  change DifferentiableAt ℝ f x at hf
  change |deriv f x| ≤  M*F₁ at hf₁
  change |f x| ≤  M*F₀ at hFval
  obtain ⟨_, hg, hg₁⟩ := hG a θ (-w) n ha' hθ hn
  have ex : r+(-w)=x := by unfold x; ring
  change DifferentiableAt ℝ g (r+(-w)) at hg
  change |deriv g (r+(-w))| ≤ A*Real.exp (-θ*(-w))*K*
    (d^2*C₁/(n:ℝ)+|θ| *(d*C₀/Real.sqrt (n:ℝ))) at hg₁
  rw [ex] at hg hg₁
  have hG₁ : |deriv g x| ≤ M*G₁ := hg₁.trans_eq (by
    unfold M G₁
    rw [show -θ*(-w)=θ*w by ring]
    ring)
  have hQ : |Q| ≤ B := by
    have e : Q=(r/T-ℓ)-w/T := by unfold Q x; rw [sub_div]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hw hT.le)]
  have hQ₂ : Q^2≤B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hQ 2
  have hU := R36_actual_potential_first a ℓ α s ha p x hf hg
  have hUb := R36_actual_potential_first_bound a ℓ α s ha hα p x hf hg
  rw [ep] at hU hUb
  change |deriv U x| ≤ P*(T*|deriv f x| * Q^2+2*f x*|Q| +|deriv g x| * H)+|s t| * |deriv f x| at hUb
  refine ⟨hU.differentiableAt,hUb.trans ?_⟩
  have a₁ : T*|deriv f x| * Q^2≤T*(M*F₁)*B^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf₁ hT.le) hQ₂ (sq_nonneg _) (by positivity)
  have a₂ : 2*f x*|Q| ≤ 2*(M*F₀)*B :=
    mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hFval) (by norm_num)) hQ
      (abs_nonneg _) (by positivity)
  have a₃ := mul_le_mul_of_nonneg_right hG₁ hH
  have eB := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a₁ a₂) a₃) hP)
    (mul_le_mul_of_nonneg_left hf₁ (abs_nonneg (s t)))
  exact eB.trans_eq (by unfold M P H; ring)

#print axioms R36_actual_potential_reachable_first
end StrongMaximalEndpoint
