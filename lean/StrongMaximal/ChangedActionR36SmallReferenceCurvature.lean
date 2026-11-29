import StrongMaximal.ChangedActionR36ShiftedLaplace
import StrongMaximal.ChangedActionR36QuadraticWeight

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2600000 in
/-- The raw reference payoff has a small second derivative, since the
exponential convolution cancels its main density term. -/
theorem R36_small_reference_curvature (a μ θ : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N) (hn : 0<n)
    (hθ : |θ|≤1/12) (hθUpper : θ≤3/64) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a θ
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let v := fun x => (referencePayoff a N t x).toReal
    let q := 1-θ
    let F₀ := q*(R41_densityConst 0/S)
    let C := 8321*((|θ|/q+1/(N:ℝ))*F₀+
      ((2*R41_centerConst 1+2*R41_densityConst 2)*(1/q^2)+2*R41_densityConst 2/q^3)/(T*Real.sqrt T))
    0 ≤ C ∧ ∀ z≥0, |deriv (deriv v) (r-z)|≤C*A*Real.exp (z/16) := by
  intro t T r S A v q F₀ C
  let D := 2*R41_centerConst 1
  let E := 2*R41_densityConst 2
  let P := T*Real.sqrt T
  let f := R41_referenceDensity a t
  let B := (|θ|/q+1/(N:ℝ))*F₀
  let A₁ := (E/q^2)/P
  let A₀ := B+(D*(1/q^2)+E/q^3)/P
  have ht : θ<1 := by linarith
  have hq : 0 < q := sub_pos.mpr ht
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by unfold D R41_centerConst; positivity [Real.pi_pos]
  have hE : 0 ≤ E := by unfold E R41_densityConst; positivity
  have hP : 0 < P := by unfold P; positivity
  have hF₀ : 0≤F₀ := by unfold F₀ R41_densityConst; positivity
  have hB : 0≤B := by unfold B; positivity
  have hA₁ : 0≤A₁ := by unfold A₁; positivity
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have eC : C=8321*(A₁+A₀) := by unfold C A₁ A₀ B D E P; ring
  refine ⟨by rw [eC]; positivity,?_⟩
  intro z hz
  let x := r-z
  let M := A*Real.exp (θ*z)
  let R := R36_exponentialBackward f x
  have hM : 0≤M := mul_nonneg hA (Real.exp_nonneg _)
  have H := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x).2.deriv
  change deriv (deriv v) x=R-(1-1/(N:ℝ))*f x at H
  have hLap := R36_actual_signed_shifted_laplace_error a θ n hθ hscaled hCut hSkew hErr z hz
  change |R-f x/q|≤M/P*((D+E*z)*(1/q^2)+E/q^3) at hLap
  have hf := R36_signed_shifted_density_value a θ (p:=n+13) (by omega) hscaled ht z
  simp only [show n+13+3=t by unfold t; omega] at hf
  change |f x|≤M*F₀ at hf
  rw [H,show R-(1-1/(N:ℝ))*f x=(R-f x/q)+(θ/q+1/(N:ℝ))*f x by
    unfold q; field_simp [hN'.ne',sub_ne_zero.mpr ht.ne'] <;> ring]
  have hk : |θ/q+1/(N:ℝ)|≤|θ|/q+1/(N:ℝ) := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div,abs_of_pos hq,abs_of_pos (one_div_pos.mpr hN')]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := add_le_add hLap (mul_le_mul hk hf (abs_nonneg _) (by positivity))
  refine h.trans ((le_of_eq (show M/P*((D+E*z)*(1/q^2)+E/q^3)+(|θ|/q+1/(N:ℝ))*(M*F₀)=
      M*(0*(0+z/1)^2+A₁*(0+z/1)+A₀) by unfold A₁ A₀ B; ring)).trans ?_)
  have hW := R36_reachable_quadratic_weight (T:=1) (B:=0) (by norm_num) le_rfl hz hθUpper hA₀ hA₁
      (show (0:ℝ)≤0 from le_rfl)
  have hW' : Real.exp (θ*z)*(0*(0+z/1)^2+A₁*(0+z/1)+A₀)≤C*Real.exp (z/16) := by
    rw [eC]
    simpa only [div_one,zero_add,zero_mul,mul_one] using hW
  unfold M
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hW' hA).trans_eq (by ring)

#print axioms R36_small_reference_curvature
end StrongMaximalEndpoint
