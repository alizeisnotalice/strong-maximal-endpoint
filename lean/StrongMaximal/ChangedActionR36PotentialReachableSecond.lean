import StrongMaximal.ChangedActionR36PotentialSecond
import StrongMaximal.ChangedActionR36PhysicalAuxSecond
import StrongMaximal.ChangedActionR36LeftSaddle

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2600000 in
/-- Second spatial derivative of the true corrected potential on every reachable
left translation, at a fixed signed saddle. Quantifies the whole polynomial
budget before absorption by a slightly larger exponential weight. -/
theorem R36_actual_potential_reachable_second :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (a θ ℓ α : ℝ) (s : ℕ→ℝ) (n : ℕ) (w : ℝ),
      0 ≤ a → 0 ≤ α → |a|≤3 → |(1-θ)*a| ≤ 3 → θ<1 → 0<n → 0 ≤ w →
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
      let F₂ := d^3*(R41_densityConst 2/S^3)+2*|θ| *(d^2*(R41_densityConst 1/S^2))+θ^2*F₀
      let G₂ := K*(d^3*C₂/(Real.sqrt (n:ℝ))^3+2*|θ| *(d^2*C₁/(n:ℝ))+θ^2*(d*C₀/Real.sqrt (n:ℝ)))
      let B := |r/T-ℓ|+w/T
      let U := R41_poissonPotential a ℓ α s t
      DifferentiableAt ℝ (deriv U) (r-w) ∧
        |deriv (deriv U) (r-w)| ≤ A*Real.exp (θ*w)*
          (α*(actionP a/8)*(T*F₂*B^2+4*F₁*B+2*F₀/T+G₂*(R36_harmonic t-1))+|s t| *F₂) := by
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hG⟩ := R36_physical_auxiliary_second
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro a θ ℓ α s n w ha hα hOriginal ha' hθ hn hw t T r A S d q K F₀ F₁ F₂ G₂ B U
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
  have hF₂ : 0 ≤ F₂ := by unfold F₂ R41_densityConst; positivity [Real.pi_pos]
  obtain ⟨d_f, hdf, hdf₂⟩ := R36_signed_physical_density_second a θ (p:=p)
    (by unfold p; omega) ha' hθ w
  simp only [ep] at hdf hdf₂
  change HasDerivAt (deriv f) d_f x at hdf
  change |d_f|≤M*F₂ at hdf₂
  obtain ⟨d_g, hdg, hdg₂⟩ := hG a θ (-w) n ha' hθ hn
  have ex : r+(-w)=x := by unfold x; ring
  change HasDerivAt (deriv g) d_g (r+(-w)) at hdg
  rw [ex] at hdg
  have hG₂ : |d_g|≤M*G₂ := hdg₂.trans_eq (by
    unfold M G₂ K d q A r T t
    rw [show -θ*(-w)=θ*w by ring]
    ring)
  have hQ : |Q| ≤ B := by
    have e : Q=(r/T-ℓ)-w/T := by unfold Q x; rw [sub_div]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hw hT.le)]
  have hQ₂ : Q^2≤B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hQ 2
  have hU := R36_actual_potential_second a ℓ α s ha hOriginal n hn x d_f d_g hdf hdg
  refine ⟨hU.differentiableAt,?_⟩
  rw [hU.deriv]
  have hL : |P*(T*d_f*Q^2+4*deriv f x*Q+2*f x/T+d_g*H)+s t*d_f|≤
      P*(T*|d_f| * Q^2+4*|deriv f x| * |Q| +2*|f x|/T+|d_g| * H)+|s t| * |d_f| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul P,abs_of_nonneg hP,abs_mul (s t)]
    apply add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hP
    calc
      _ ≤ |T*d_f*Q^2+4*deriv f x*Q+2*f x/T|+|d_g*H| := abs_add_le _ _
      _ ≤ (|T*d_f*Q^2+4*deriv f x*Q|+|2*f x/T|)+|d_g*H| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|T*d_f*Q^2|+|4*deriv f x*Q|)+|2*f x/T|)+|d_g*H| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = _ := by
        simp only [abs_mul,abs_div,abs_of_nonneg hT.le,abs_of_nonneg (sq_nonneg Q),
           abs_of_nonneg hH,abs_of_nonneg (show (0:ℝ)≤4 by norm_num),abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  refine hL.trans ?_
  have a₁ : T*|d_f| * Q^2≤T*(M*F₂)*B^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdf₂ hT.le) hQ₂ (sq_nonneg _) (by positivity)
  have a₂ : 4*|deriv f x| * |Q|≤4*(M*F₁)*B :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf₁ (by norm_num)) hQ (abs_nonneg _) (by positivity)
  have a₃ : 2*|f x|/T≤2*(M*F₀)/T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFval (by norm_num)) hT.le
  have a₄ := mul_le_mul_of_nonneg_right hG₂ hH
  have eB := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄) hP)
    (mul_le_mul_of_nonneg_left hdf₂ (abs_nonneg (s t)))
  exact eB.trans_eq (by unfold M P H; ring)

#print axioms R36_actual_potential_reachable_second
end StrongMaximalEndpoint
