import StrongMaximal.ChangedActionR43SignedDensityJets

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

private noncomputable def R43_edgeG4 (x : ℝ) : ℝ := (3-6*x^2+x^4)*edgeG x
private noncomputable def R43_edgeG5 (x : ℝ) : ℝ := (-15*x+10*x^3-x^5)*edgeG x

private theorem edgeG3_deriv (x : ℝ) : HasDerivAt edgeG3 (R43_edgeG4 x) x := by
  have h := (((hasDerivAt_id x).const_mul 3).sub ((hasDerivAt_id x).pow 3)).mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; rfl
  · simp [R43_edgeG4,edgeG1]; ring

private theorem R43_edgeG4_deriv (x : ℝ) : HasDerivAt R43_edgeG4 (R43_edgeG5 x) x := by
  have hp := ((hasDerivAt_const x (3:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul 6)).add
    ((hasDerivAt_id x).pow 4)
  have h := hp.mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; rfl
  · simp [R43_edgeG5,edgeG1]; ring


/-- The odd correction contributes exactly zero to the second derivative at
the center. This is needed to retain the main curvature coefficient -1. -/
theorem R43_edgeRef_even_center_two (κ : ℝ) :
    edgeRef κ 0=edgeG 0 ∧ iteratedDeriv 2 (edgeRef κ) 0= -edgeG 0 := by
  let F := fun x => edgeG1 x-κ/6*R43_edgeG4 x
  have h₁ : deriv (edgeRef κ)=F := by
    funext x
    exact ((edgeG_hasDerivAt x).sub ((edgeG3_deriv x).const_mul (κ/6))).deriv
  have h₂ : deriv F 0=edgeG2 0-κ/6*R43_edgeG5 0 :=
    ((edgeG1_hasDerivAt 0).sub ((R43_edgeG4_deriv 0).const_mul (κ/6))).deriv
  constructor
  · unfold edgeRef edgeG3
    simp
  · change iteratedDeriv (1+1) (edgeRef κ) 0=_
    rw [iteratedDeriv_succ,iteratedDeriv_one,h₁,h₂]
    simp [edgeG2,R43_edgeG5]


set_option maxHeartbeats 6000000 in
/-- The variance-scaled centered curvature has its exact Gaussian coefficient:
after adding the density value, the remaining even Edgeworth error is O(1/(tσ)). -/
theorem R43_zero_tilt_even_center (a : ℝ) (n : ℕ) (ha : |a|≤3) :
    let t := n+16
    let T := (t:ℝ)
    let S := tiltedStandardDeviation a 0 t
    let g := actualCenteredTiltedDensity a 0 (n+15)
    |S^2*iteratedDeriv 2 g 0+g 0|≤
      (|R41_errorConst 0|+|R41_errorConst 2|)/(2*Real.pi*T*S) := by
  intro t T S g
  let p := n+13
  have e₀ : p+2=n+15 := by unfold p; omega
  have e₁ : p+3=t := by unfold p t; omega
  let κ := tiltedSkewness a 0 t
  let G := fun x : ℝ => S⁻¹*edgeRef κ (x/S)
  have hS : 0<S := tiltedStandardDeviation_pos a 0 (by unfold t; omega) (by norm_num)
  have hT : 0<T := by unfold T t; positivity
  have hπ : 0<Real.pi := Real.pi_pos
  have hg : ContDiff ℝ 2 g := by
    have h := (actualCenteredTiltedDensity_higher_bound a 0 p 2 (by omega) ha le_rfl (by norm_num)).1
    simpa only [e₀,Nat.cast_ofNat] using h
  have hE : ContDiff ℝ 2 (edgeRef κ) := by
    unfold edgeRef
    simp only [edgeG3,edgeG_closed]
    fun_prop
  have hG : ContDiff ℝ 2 G := contDiff_const.mul (hE.comp (contDiff_id.div_const S))
  have eG : G 0=edgeG 0/S := by
    unfold G
    rw [zero_div,(R43_edgeRef_even_center_two κ).1,div_eq_mul_inv,mul_comm]
  have eG₂ : iteratedDeriv 2 G 0=-edgeG 0/S^3 := by
    have he : G=fun x : ℝ => S⁻¹*edgeRef κ (S⁻¹*x) := by
      funext x
      unfold G
      rw [div_eq_mul_inv,mul_comm x]
    rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hE]
    simp only [mul_zero,(R43_edgeRef_even_center_two κ).2]
    field_simp [hS.ne'] <;> ring
  have h₀ := (actualCenteredTiltedDensity_higher_error a 0 p 0 (by omega) ha le_rfl (by norm_num)).2 0
  have h₂ := (actualCenteredTiltedDensity_higher_error a 0 p 2 (by omega) ha le_rfl (by norm_num)).2 0
  simp only [e₀,e₁,iteratedDeriv_zero] at h₀ h₂
  change |g 0-G 0|≤tiltedOrderBudget a 0 (t-(0+2)) 0/(2*Real.pi*S^(0+1)) at h₀
  change |iteratedDeriv 2 (g-G) 0|≤tiltedOrderBudget a 0 (t-(2+2)) 2/(2*Real.pi*S^(2+1)) at h₂
  rw [iteratedDeriv_sub hg.contDiffAt hG.contDiffAt] at h₂
  have hErr (j : ℕ) (hj : j≤2) :
      tiltedOrderBudget a 0 (t-(j+2)) j≤|R41_errorConst j|/T := by
    have h := R41_tiltedOrderBudget_le a 0 (t-(j+2)) j (by unfold t; omega) ha (by norm_num)
    rw [show t-(j+2)+(j+2)=t by unfold t; omega] at h
    exact h.trans (div_le_div_of_nonneg_right (le_abs_self _) hT.le)
  have h₀' := h₀.trans (div_le_div_of_nonneg_right (hErr 0 (by norm_num)) (by positivity))
  have h₂' := h₂.trans (div_le_div_of_nonneg_right (hErr 2 (by norm_num)) (by positivity))
  have hAdd :
      S^2*iteratedDeriv 2 g 0+g 0=S^2*(iteratedDeriv 2 g 0-iteratedDeriv 2 G 0)+(g 0-G 0) := by
    rw [eG,eG₂]
    field_simp [hS.ne'] <;> ring
  rw [hAdd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg S)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂' (sq_nonneg S)) h₀').trans_eq ?_
  ring_nf
  field_simp [hS.ne',hT.ne',hπ.ne'] <;> ring

#print axioms R43_edgeRef_even_center_two
#print axioms R43_zero_tilt_even_center
end StrongMaximalEndpoint
