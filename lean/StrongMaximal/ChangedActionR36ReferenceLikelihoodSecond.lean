import StrongMaximal.ChangedActionR36SignedReferenceSecond

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem R36_signed_reference_second_with_likelihood (a μ θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (hθ : θ≤1/32) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let f := R41_referenceDensity a t
    let v := fun x => (referencePayoff a N t x).toReal
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let B := (2-θ)*(R41_densityConst 0/S)
    0≤B ∧ ∀ z≥0, |deriv (deriv v) (r-z)|≤B*A*Real.exp (z/16) := by
  intro t r f v S A B
  let J := R41_densityConst 0/S
  let D := (1-θ)*J
  have ht : θ<1 := by linarith
  have hS : 0 < S := tiltedStandardDeviation_pos ((1-θ)*a) 0 (by unfold t; omega) (by norm_num)
  have hS' : 0 < tiltedStandardDeviation a θ t := tiltedStandardDeviation_pos a θ (by unfold t; omega) ht
  have hJ : 0 ≤ J := by unfold J R41_densityConst; positivity [Real.pi_pos]
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := mul_nonneg (sub_nonneg.mpr ht.le) hJ
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by linarith) hJ
  have hV : 0 < v r := (R36_reference_toReal_finite a hN t r).1
  have hf₀ : ∀ x,0≤f x := fun x => (R41_referenceDensity_bounds ha t x).1
  have hDb (z : ℝ) (hz : 0≤z) : f (r-z)≤(A*D)*Real.exp (θ*z) := by
    have H := R36_signed_shifted_density_value a θ hp hscaled ht z
    exact ((le_abs_self _).trans H).trans_eq (by unfold D J; ring)
  refine ⟨hB,?_⟩
  intro z hz
  have hE := R36_backward_bound_by_signed_density f ht hf₀ hDb z hz
  have hEn : 0≤R36_exponentialBackward f (r-z) := by
    rw [R43_backward_as_left_shift]
    exact integral_nonneg (fun u => mul_nonneg (Real.exp_nonneg _) (hf₀ _))
  have H := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) (r-z)).2.deriv
  change deriv (deriv v) (r-z)=R36_exponentialBackward f (r-z)-(1-1/(N:ℝ))*f (r-z) at H
  rw [H]
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hc : 0≤1-1/(N:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity : 0<(N:ℝ))).mpr hn)
  have hk : 1-1/(N:ℝ)≤1 := sub_le_self _ (by positivity)
  have hh := mul_le_mul hk (hDb z hz) (hf₀ _) zero_le_one
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hEn,abs_of_nonneg (mul_nonneg hc (hf₀ _))]
  have hfirst := add_le_add hE (hh.trans_eq (one_mul _))
  refine hfirst.trans ?_
  have e : A*D*Real.exp (θ*z)/(1-θ)+A*D*Real.exp (θ*z)=
      A*((2-θ)*J)*Real.exp (θ*z) := by
    unfold D
    field_simp [sub_ne_zero.mpr ht.ne']
    <;> ring
  rw [e]
  have hfactor : 0≤(2-θ)*J := mul_nonneg (by linarith) hJ
  have hp' := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hθ hz,hz] : θ*z≤z/16)
  refine (mul_le_mul_of_nonneg_left hp' (mul_nonneg hA hfactor)).trans_eq ?_
  unfold B
  ring

#print axioms R36_signed_reference_second_with_likelihood
end StrongMaximalEndpoint
