import StrongMaximal.ChangedActionR36MgfReal
import StrongMaximal.ChangedActionR36AuxValue

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2400000 in
/-- Same-tilt physical derivative, with explicit value and derivative
budgets for the centered auxiliary combination. -/
theorem R36_physical_auxiliary_jet :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ (a θ x : ℝ) (n : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      let t := n+16
      let y := (t:ℝ)*saddleMean a θ
      let A := (actionMGF a θ^t*weightExp (-θ*y)).toReal
      let s := 1-θ
      let q := tiltedActionP a θ
      let K := s⁻¹^2+a^2*q*(1-q)
      let g := R36_actualPairFullDensity a (n+13)
      |g (y+x)| ≤ A*Real.exp (-θ*x)*K*(s*C₀/Real.sqrt (n:ℝ)) ∧
      DifferentiableAt ℝ g (y+x) ∧
      |deriv g (y+x)| ≤ A*Real.exp (-θ*x)*K*
        (s^2*C₁/(n:ℝ)+|θ| * (s*C₀/Real.sqrt (n:ℝ))) := by
  obtain ⟨C₀,hC₀,hVal⟩ := R36_aux_signed_value_le
  obtain ⟨C₁,hC₁,hDer⟩ := R36_aux_signed_deriv_le
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro a θ x n ha hθ hn t y A s q K g
  let P := s⁻¹^2
  let Q := a^2*q*(1-q)
  let f₁ := R41_auxPhysicalDensity a θ (n+17) (n+16) t 0
  let f₂ := R41_auxPhysicalDensity a θ (n+15) (n+14) t a
  let f := fun u => P*f₁ u+Q*f₂ u
  let M := s*C₀/Real.sqrt (n:ℝ)
  let D := s^2*C₁/(n:ℝ)
  have hP : 0 ≤ P := sq_nonneg _
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (sq_nonneg _) (tiltedActionP_nonneg a θ))
    (sub_nonneg.mpr (tiltedActionP_le_one a θ))
  have hS : 0 < s := sub_pos.mpr hθ
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hfac : 0 ≤ A*Real.exp (-θ*x) := mul_nonneg hA (Real.exp_nonneg _)
  have hX : 0 < (n:ℝ) := by exact_mod_cast hn
  have hX2 : (n:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show n≤n+2 by omega)
  have e (u : ℝ) : g (y+u)=A*Real.exp (-θ*u)*f u := by
    have h := R36_actual_auxiliary_from_centered a θ hθ (n+13) u
    simpa only [t,y,A,s,q,P,Q,f,g,f₁,f₂,show n+13+3=n+16 by omega,show n+13+4=n+17 by omega,
      show n+13+2=n+15 by omega,show n+13+1=n+14 by omega] using h
  have hv₁ : |f₁ x|≤M := by
    have h := hVal a θ 0 x (n+2) t ha hθ (by omega)
    simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at h
    exact h.trans (div_le_div_of_nonneg_left (mul_nonneg hS.le hC₀) (Real.sqrt_pos.mpr hX)
      (Real.sqrt_le_sqrt hX2))
  have hv₂ : |f₂ x|≤M := hVal a θ a x n t ha hθ hn
  have hAbs (u v L : ℝ) (hu : |u| ≤ L) (hv : |v| ≤ L) :
      |P*u+Q*v|≤K*L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg hQ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hP) (mul_le_mul_of_nonneg_left hv hQ)).trans_eq (by
      unfold K P Q
      ring)
  have hv : |f x|≤K*M := hAbs _ _ M hv₁ hv₂
  constructor
  · rw [e x,abs_mul,abs_of_nonneg hfac]
    exact (mul_le_mul_of_nonneg_left hv hfac).trans_eq (by unfold M; ring)
  obtain ⟨hd₁,hd₁b⟩ := hDer a θ 0 x (n+2) t ha hθ (by omega)
  obtain ⟨hd₂,hd₂b⟩ := hDer a θ a x n t ha hθ hn
  simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at hd₁ hd₁b
  change DifferentiableAt ℝ f₁ x at hd₁
  change DifferentiableAt ℝ f₂ x at hd₂
  have hdB₁ : |deriv f₁ x|≤D := hd₁b.trans
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg s) hC₁) hX hX2)
  have hdB₂ : |deriv f₂ x|≤D := hd₂b
  let d := P*deriv f₁ x+Q*deriv f₂ x
  have hd : HasDerivAt f d x :=
    ((hd₁.hasDerivAt).const_mul P).add ((hd₂.hasDerivAt).const_mul Q)
  have hdx : |d|≤K*D := hAbs _ _ D hdB₁ hdB₂
  have hExp : HasDerivAt (fun u : ℝ => A*Real.exp (-θ*u))
      (A*(Real.exp (-θ*x)*(-θ))) x := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul (-θ)).exp.const_mul A)
  have hProd := hExp.mul hd
  have hE : (fun u => g (y+u))=(fun u => (A*Real.exp (-θ*u))*f u) := funext e
  have hTranslated : HasDerivAt (fun u => g (y+u)) (A*Real.exp (-θ*x)*(d-θ*f x)) x := by
    rw [hE]
    convert hProd using 1
    ring
  have hG : HasDerivAt g (A*Real.exp (-θ*x)*(d-θ*f x)) (y+x) := by
    have H : HasDerivAt (fun u => g (y+(u-y))) (A*Real.exp (-θ*x)*(d-θ*f x)) (y+x) := by
      have hh : HasDerivAt (fun u => g (y+u)) (A*Real.exp (-θ*x)*(d-θ*f x)) ((y+x)-y) := by
        rw [show y+x-y=x by ring]
        exact hTranslated
      exact hh.comp_sub_const (y+x) y
    simpa only [show ∀ u : ℝ, y+(u-y)=u by intro u; ring] using H
  refine ⟨hG.differentiableAt,?_⟩
  rw [hG.deriv,abs_mul,abs_of_nonneg hfac]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hfac).trans ?_
  rw [abs_mul]
  have h := add_le_add hdx (mul_le_mul_of_nonneg_left hv (abs_nonneg θ))
  exact (mul_le_mul_of_nonneg_left h hfac).trans_eq (by unfold M D; ring)

#print axioms R36_physical_auxiliary_jet
end StrongMaximalEndpoint
