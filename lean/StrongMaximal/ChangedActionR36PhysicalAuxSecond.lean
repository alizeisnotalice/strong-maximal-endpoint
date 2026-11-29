import StrongMaximal.ChangedActionR36SignedAuxSecond
import StrongMaximal.ChangedActionR36SpatialMultiplyJet
import StrongMaximal.ChangedActionR36PhysicalAuxJet

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2700000 in
theorem R36_physical_auxiliary_second :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (a θ x : ℝ) (n : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      let t := n+16
      let y := (t:ℝ)*saddleMean a θ
      let A := (actionMGF a θ^t*weightExp (-θ*y)).toReal
      let s := 1-θ
      let q := tiltedActionP a θ
      let K := s⁻¹^2+a^2*q*(1-q)
      let g := R36_actualPairFullDensity a (n+13)
      ∃ d, HasDerivAt (deriv g) d (y+x) ∧
        |d|≤A*Real.exp (-θ*x)*K*
        (s^3*C₂/(Real.sqrt (n:ℝ))^3+2*|θ| *(s^2*C₁/(n:ℝ))+θ^2*(s*C₀/Real.sqrt (n:ℝ))) := by
  obtain ⟨C₀,hC₀,hB₀⟩ := R36_aux_signed_value_le
  obtain ⟨C₁,hC₁,hB₁⟩ := R36_aux_signed_deriv_le
  obtain ⟨C₂,hC₂,hB₂⟩ := R36_aux_signed_second_le
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro a θ x n ha hθ hn t y A s q K g
  let P := s⁻¹^2
  let Q := a^2*q*(1-q)
  let f₁ := R41_auxPhysicalDensity a θ (n+17) (n+16) t 0
  let f₂ := R41_auxPhysicalDensity a θ (n+15) (n+14) t a
  let f := fun u => P*f₁ u+Q*f₂ u
  let M₀ := s*C₀/Real.sqrt (n:ℝ)
  let M₁ := s^2*C₁/(n:ℝ)
  let M₂ := s^3*C₂/(Real.sqrt (n:ℝ))^3
  have hP : 0 ≤ P := sq_nonneg _
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (sq_nonneg _) (tiltedActionP_nonneg a θ))
    (sub_nonneg.mpr (tiltedActionP_le_one a θ))
  have hS : 0 < s := sub_pos.mpr hθ
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hfac : 0 ≤ A*Real.exp (-θ*x) := mul_nonneg hA (Real.exp_nonneg _)
  have hX : 0 < (n:ℝ) := by exact_mod_cast hn
  have hX2 : (n:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show n≤n+2 by omega)
  have hp : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n+2:ℕ):ℝ) := Real.sqrt_le_sqrt hX2
  have e₀ (u : ℝ) : g (y+u)=A*Real.exp (-θ*u)*f u := by
    have h := R36_actual_auxiliary_from_centered a θ hθ (n+13) u
    simpa only [t,y,A,s,q,P,Q,f,g,f₁,f₂,show n+13+3=n+16 by omega,show n+13+4=n+17 by omega,
      show n+13+2=n+15 by omega,show n+13+1=n+14 by omega] using h
  have e : g=R36_exponential_spatial_shift f A θ y := by
    funext u
    have h := e₀ (u-y)
    rw [show y+(u-y)=u by ring] at h
    exact h
  have hAbs (u v L : ℝ) (hu : |u| ≤ L) (hv : |v| ≤ L) :
      |P*u+Q*v|≤K*L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg hQ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hP) (mul_le_mul_of_nonneg_left hv hQ)).trans_eq (by
      unfold K P Q; ring)
  have hb₀ : |f x|≤K*M₀ := by
    have h := hB₀ a θ 0 x (n+2) t ha hθ (by omega)
    simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at h
    exact hAbs _ _ _ (h.trans (div_le_div_of_nonneg_left (mul_nonneg hS.le hC₀) (Real.sqrt_pos.mpr hX) hp))
      (hB₀ a θ a x n t ha hθ hn)
  have hd₁ (u : ℝ) : DifferentiableAt ℝ f₁ u ∧ |deriv f₁ u|≤M₁ := by
    have H := hB₁ a θ 0 u (n+2) t ha hθ (by omega)
    simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at H
    exact ⟨H.1,H.2.trans (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg s) hC₁) hX hX2)⟩
  have hd₂ (u : ℝ) : DifferentiableAt ℝ f₂ u ∧ |deriv f₂ u|≤M₁ :=
    hB₁ a θ a u n t ha hθ hn
  have hfd (u : ℝ) : HasDerivAt f (P*deriv f₁ u+Q*deriv f₂ u) u :=
    (((hd₁ u).1.hasDerivAt).const_mul P).add (((hd₂ u).1.hasDerivAt).const_mul Q)
  have hb₁ : |deriv f x|≤K*M₁ := by
    rw [(hfd x).deriv]
    exact hAbs _ _ _ (hd₁ x).2 (hd₂ x).2
  obtain ⟨d₁,h₁,hB₁'⟩ := hB₂ a θ 0 x (n+2) t ha hθ (by omega)
  obtain ⟨d₂,h₂,hB₂'⟩ := hB₂ a θ a x n t ha hθ hn
  simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at h₁ hB₁'
  change HasDerivAt (deriv f₁) d₁ x at h₁
  change HasDerivAt (deriv f₂) d₂ x at h₂
  have hD : HasDerivAt (deriv f) (P*d₁+Q*d₂) x := by
    rw [show deriv f=fun u => P*deriv f₁ u+Q*deriv f₂ u from funext fun u => (hfd u).deriv]
    exact (h₁.const_mul P).add (h₂.const_mul Q)
  have hb₂ : |P*d₁+Q*d₂|≤K*M₂ := hAbs _ _ _
    (hB₁'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp _))) hB₂'
  have eX : y+x-y=x := by ring
  have hX' : HasDerivAt (deriv f) (P*d₁+Q*d₂) (y+x-y) := eX.symm ▸ hD
  have H := R36_exponential_spatial_shift_second f A θ y (y+x) _ (fun u => (hfd u).differentiableAt) hX'
  rw [← e,eX] at H
  refine ⟨_,H,?_⟩
  rw [abs_mul,abs_of_nonneg hfac]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hfac).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (abs_sub _ _) le_rfl) hfac).trans ?_
  rw [abs_mul (2*θ),abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul (θ^2),
    abs_of_nonneg (sq_nonneg θ)]
  have h := add_le_add (add_le_add hb₂ (mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ 2*|θ| by positivity)))
    (mul_le_mul_of_nonneg_left hb₀ (sq_nonneg θ))
  exact (mul_le_mul_of_nonneg_left h hfac).trans_eq (by unfold M₀ M₁ M₂; ring)

#print axioms R36_physical_auxiliary_second
end StrongMaximalEndpoint
