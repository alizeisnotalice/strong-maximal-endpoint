import StrongMaximal.ChangedActionPhaseShortInterval

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R41_actualPhase_measurable (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) :
    Measurable (R41_actualPhase a ℓ α s N t) :=
  ((measurable_const.mul (R41_poisson_measurable a ℓ t)).add
    (measurable_const.mul (R41_referenceDensity_measurable a t))).div
    ((measurable_referencePayoff a N t).ennreal_toReal)

/-- Actual physical phase in Equation (14), uniform over all actions.
The short-interval and full-predecessor requirements are derived, not supplied
as hypotheses about w. -/
theorem R41_actualPhase_equation14 (α S K : ℝ) (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) :
    ∃ G A B C : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧
      ∀ (a ℓ c θ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n →
      0 ≤ s (n+16) → s (n+16)≤S →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      |saddleMean a 0-ℓ|≤K*θ →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 10≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      (5*A)*θ^2≤1/6 → B*θ^2≤((11/12:ℝ)*(1/4))/2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      let w := R41_actualPhase a ℓ α s N t
      let law := R41_payoffDoob a c N t r
      Real.log (∫ z, Real.exp (w (r-z)) ∂law) - (∫ z, w (r-z) ∂law)≤C*θ^4 := by
  obtain ⟨G,hG,A,hA,hDer⟩ := R41_actualPhase_equation13_short_interval α S K hα hS hK
  obtain ⟨B,hB,hEnv⟩ := R41_phase_global_envelope α S K hα hS hK
  let C := (4*(R41_densityConst 0/R41_floorConst))*
    ((5*A)^2*changedActionMomentConst*Real.exp (1/6)+(6/11)*B^2*(8/((11/12:ℝ)*(1/4))^2))
  have hC : 0≤C := by unfold C R41_densityConst; positivity [R41_floorConst_pos,changedActionMomentConst_pos]
  refine ⟨G,A,B,C,hG,hA,hB,hC,?_⟩
  intro a ℓ c θ s N n hN ha0 ha hc hθ h2 hn hs hsS hCut hSkew hErr hMatch hWidth hG' hsc hsize hshort hlong t r w law
  let T := (t:ℝ)
  have hT : 1≤T := by unfold T t; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hlog : 0≤Real.log T := Real.log_nonneg hT
  have hθ1 : θ≤1/12 := by linarith
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hs' : |s (n+16)|≤S := by rwa [abs_of_nonneg hs]
  have hD := hDer a ℓ θ (1/4) s N n hN ha0 ha' hθ h2 (by omega) (by norm_num) hsc hs'
    hCut hSkew hErr hMatch hWidth hG'
  have hE (r' : ℝ) (hr' : r'≤r) : 0≤w r' ∧ w r'≤B*T*θ^3 :=
    hEnv a ℓ θ r' s N n hN ha0 ha hθ h2 hn hs hsS hCut hSkew hErr hr' hMatch
      (by nlinarith only [hWidth,hlog]) (by linarith only [hsc])
  have hp : 9≤n+13 := by omega
  have e₁ : n+13+3=n+16 := by omega
  have e₂ : n+13+4=n+17 := by omega
  have hW : Measurable w := R41_actualPhase_measurable a ℓ α s N t
  have h := R41_phase_log_defect_of_physical_bounds a c θ A B (1/4) hN (p:=n+13) hp hθ hθ1 ha0 ha hc
    (by rw [e₂]; push_cast at hCut ⊢; linarith)
    (by rw [e₂]; push_cast at hSkew ⊢; linarith)
    (by rw [e₂]; have H := mul_nonneg (show 0≤Real.pi by positivity) halfNormalFloor_pos.le;
        push_cast at hErr ⊢; nlinarith only [H,hErr])
    (by rw [e₂]; change 4≤((n+17:ℕ):ℝ)*θ^2
        have h : T*θ^2≤((n+17:ℕ):ℝ)*θ^2 := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg θ); unfold T t; exact_mod_cast (show n+16≤n+17 by omega)
        exact (show 4≤T*θ^2 by nlinarith only [hWidth,hlog]).trans h)
    (by simpa only [e₁] using hsize)
    hA hB (by norm_num) hshort hlong w hW
  simp only [e₁,show n+16+1=n+17 by omega] at h
  apply h
  · exact fun r' hr' => (hD r' hr').1.differentiableAt (by norm_num)
  · exact fun r' hr' => (hD r' hr').2.1
  · exact hE

#print axioms R41_actualPhase_equation14
end StrongMaximalEndpoint
