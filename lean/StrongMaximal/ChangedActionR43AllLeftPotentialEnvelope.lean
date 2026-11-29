import StrongMaximal.ChangedActionR43AllLeftGaussian
import StrongMaximal.ChangedActionR43LinearizedEarlyGap

namespace StrongMaximalEndpoint

private theorem R43_left_phase_scalar (T y ℓ z D : ℝ)
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hy : |y| ≤ 5) (hPhase : |y-ℓ| ≤ D) :
    T*((T*y+(y-z))/T-ℓ)^2 ≤ (2*D^2+104)*(T+z^2/T) := by
  have hT₀ : 0<T := by linarith only [hT]
  have e : T*((T*y+(y-z))/T-ℓ)^2=(T*(y-ℓ)+(y-z))^2/T := by
    field_simp [hT₀.ne'] <;> ring
  rw [e]
  have hP : (y-ℓ)^2 ≤ D^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hPhase 2
  have hY : y^2 ≤ 25 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hy 2
    norm_num [sq_abs] at H
    exact H
  have hN₁ := sq_nonneg (T*(y-ℓ)-(y-z))
  have hN₂ := sq_nonneg (y+z)
  have hS : (T*(y-ℓ)+(y-z))^2 ≤ 2*(T^2*(y-ℓ)^2)+4*y^2+4*z^2 := by
    nlinarith only [hN₁,hN₂]
  have hN : (T*(y-ℓ)+(y-z))^2 ≤ (2*D^2)*T^2+100+4*z^2 := by
    have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*T^2 by positivity)
    nlinarith only [h,hY,hS]
  apply (div_le_iff₀ hT₀).2
  refine hN.trans ?_
  have e' : (2*D^2+104)*(T+z^2/T)*T=(2*D^2+104)*(T^2+z^2) := by
    field_simp [hT₀.ne'] <;> ring
  rw [e']
  have hT₂ : 1 ≤ T^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hT 2
  nlinarith only [hT₂,sq_nonneg z,mul_nonneg (sq_nonneg D) (sq_nonneg z)]

set_option maxHeartbeats 10000000 in
/-- The whole left predecessor potential has the true physical quadratic
and logarithmic majorant, and the same bound simplified to C T f. -/
theorem R43_all_left_predecessor_potential_envelope (P₀ D S : ℝ)
    (hP₀ : 0 ≤ P₀) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a μ q z ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0 ≤ a → μ=1+Real.exp (-μ) → 0<N → 0<n → 0<q → q ≤ 1/12 → 0 ≤ z →
      1 ≤ (N:ℝ)*q → |(1+q)*a| ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let P := α*(actionP a/8)
      let U := R41_poissonPotential a ℓ α s t (R-z)
      0 ≤ P → P ≤ P₀ → 0 ≤ s t → s t ≤ S → |y-ℓ| ≤ D → 1 ≤ T*q^2 →
      0 ≤ U ∧ U ≤ C*(T+z^2/T+Real.log T)*f*Real.exp (-q*z) ∧ U ≤ 4*C*T*f := by
  obtain ⟨Cj,hCj,Hj⟩ := R43_all_left_predecessor_aux_envelope
  let Cf := 64*R41_densityConst 0/(halfNormalFloor/56)
  let M := P₀*(2*D^2+104)*Cf+P₀*Cj+S*Cf
  have hCf : 0 ≤ Cf := by unfold Cf R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M*Real.exp (5/12),by positivity,?_⟩
  intro a μ q z ℓ α N n s ha hμ hN hn hq hq' hz hGate hscaled hCut hSkew hErr
    t T y R f P U hP hP' hs hs' hPhase hScale
  let r := R-z
  let p := n+13
  let F := R41_referenceDensity a t r
  let J := R36_actualPairFullDensity a p r
  let H := R36_harmonic t-1
  let E := Real.exp (-q*z+q*y)
  let B := T+z^2/T+Real.log T
  let Lag := T*(r/T-ℓ)^2
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hT₀ : 0<T := by linarith only [hT]
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have hB : 0 ≤ B := by unfold B; positivity
  have hF₀ : 0 ≤ F := (R41_referenceDensity_bounds ha t r).1
  have hJ₀ : 0 ≤ J := by
    have hp := (actionP_pos a).le
    have hp' := sub_nonneg.mpr (actionP_le_one a)
    unfold J R36_actualPairFullDensity
    exact add_nonneg (R36_mixedDensity_nonneg _ _ _ _ _ hp hp')
      (mul_nonneg (by positivity) (R36_mixedDensity_nonneg _ _ _ _ _ hp hp'))
  have hLag₀ : 0 ≤  Lag := by unfold Lag; positivity
  obtain ⟨hH₀,hH⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
  have hH₀ : 0 ≤ H := hH₀
  have hH' : H ≤ B := by unfold B; linarith only [hH,show 0 ≤ z^2/T by positivity,hT]
  have hBol : 1 ≤ B := by unfold B; linarith only [hL,hT,show 0 ≤ z^2/T by positivity]
  have ⟨hf,_,hF,_⟩ := R43_all_left_predecessor_reference_envelope a μ q z N n ha hμ hN hq hq'
    hGate hscaled hCut hSkew hErr
  have hF' : F ≤ Cf*f*E := (le_abs_self F).trans hF
  have hJ : J ≤ Cj*f*E :=
    (le_abs_self J).trans (Hj a μ q z N n ha hμ hN hn hq hq' hGate hscaled hCut hSkew hErr)
  have ha' : a ≤ 3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+q)*a)] at hscaled
    nlinarith only [hscaled,mul_nonneg hq.le ha]
  have hy : |y| ≤ 5 := R36_signed_saddle_abs_le_five a (-q) ha ha' (by linarith only [hq])
  have hr : r=T*y+(y-z) := by unfold r R T; push_cast; ring
  have hLag : Lag ≤ (2*D^2+104)*B := by
    unfold Lag
    rw [hr]
    exact (R43_left_phase_scalar T y ℓ z D hT hD hy hPhase).trans
      (mul_le_mul_of_nonneg_left (by unfold B; linarith only [hL]) (by positivity))
  have ht : p+3=t := by unfold p t; omega
  have hClosed := R36_poisson_closed_pointwise ha ℓ p r
  rw [ht] at hClosed
  have e : U=P*(Lag*F+J*H)+s t*F := by
    unfold U R41_poissonPotential
    change α*R41_poisson a ℓ t r+s t*F=_
    rw [hClosed]
    unfold R36_closedPoisson
    rw [ht]
    change α*((actionP a/8)*(T*(F*(r/T-ℓ)^2)+J*H))+s t*F=_
    unfold P Lag
    ring
  have hU₀ : 0 ≤ U := by
    rw [e]; exact add_nonneg (mul_nonneg hP (add_nonneg (mul_nonneg hLag₀ hF₀) (mul_nonneg hJ₀ hH₀)))
      (mul_nonneg hs hF₀)
  have H₁ := mul_le_mul hLag hF' hF₀ (show 0 ≤ (2*D^2+104)*B by positivity)
  have H₂ := mul_le_mul hJ hH' hH₀ (show 0 ≤ Cj*f*E by positivity)
  have H₃ := mul_le_mul hs' hF' hF₀ hS
  have hTemp : U ≤ M*B*f*E := by
    rw [e]
    have H := mul_le_mul hP' (add_le_add H₁ H₂) (add_nonneg (mul_nonneg hLag₀ hF₀) (mul_nonneg hJ₀ hH₀)) hP₀
    refine (add_le_add H H₃).trans ?_
    have S' := mul_le_mul_of_nonneg_right hBol (show 0 ≤ S*(Cf*f*E) by positivity)
    unfold M
    nlinarith only [S']
  have hqy : q*y ≤ 5/12 := by
    have h := mul_le_mul_of_nonneg_left ((le_abs_self y).trans hy) hq.le
    linarith only [h,hq']
  have hE : E ≤ Real.exp (-q*z)*Real.exp (5/12) := by
    unfold E
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hqy) (Real.exp_nonneg _)
  have hBound : U ≤ (M*Real.exp (5/12))*B*f*Real.exp (-q*z) :=
    hTemp.trans ((mul_le_mul_of_nonneg_left hE (show 0 ≤ M*B*f by positivity)).trans_eq (by ring))
  have hDamp : B*Real.exp (-q*z) ≤ 4*T :=
    R43_early_predecessor_polynomial_envelope T q z hT hq hz hScale
  have hUniform := mul_le_mul_of_nonneg_left hDamp (show 0 ≤ M*Real.exp (5/12)*f by positivity)
  have e₀ : (M*Real.exp (5/12))*B*f*Real.exp (-q*z)=(M*Real.exp (5/12)*f)*(B*Real.exp (-q*z)) := by ring
  exact ⟨hU₀,hBound,(hBound.trans (e₀.le.trans hUniform)).trans_eq (by ring)⟩

#print axioms R43_all_left_predecessor_potential_envelope
end StrongMaximalEndpoint
