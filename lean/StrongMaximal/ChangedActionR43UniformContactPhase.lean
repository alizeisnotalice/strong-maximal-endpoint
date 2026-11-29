import StrongMaximal.ChangedActionR43PhaseDecayBudgets

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6900000 in
/-- Uniform true phase estimate on a two-sided cube-root contact band.
The signed translation is allowed to be as large as q/T^(1/12).
The constant depends only on the band and source bounds. -/
theorem R43_uniform_contact_phase (l U S : ℝ) (hl : 0<l) (hU : 0≤ U) (hS : 0≤ S) :
    ∃ M : ℝ, 0<M ∧ ∀ (a q ℓ α : ℝ) (n : ℕ) (s : ℕ→ℝ),
      0<n → 0≤ a → 0<q → q≤1/12 → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let x := T^((1:ℝ)/12)
      let r := T*saddleMean a (-q)
      let P := α*(actionP a/8)
      let v := tiltedVariance a (-q)
      let K := T*v*q^2
      let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/R41_referenceDensity a t (r+u)
      |actionMean a-ℓ|≤q/x → 0<P → |s t|/P≤ S →
      l^3≤T*q^3 → T*q^3≤U^3 → 8*M≤x →
      (P*T*v^2*q^2)/2≤B 0 ∧
      |K*deriv B 0/(q*B 0)+2|≤12*(M/x) ∧
      |K*iteratedDeriv 2 B 0/(q^2*B 0)|≤2*(M/x) ∧
      |K*iteratedDeriv 3 B 0/(q^3*B 0)|≤2*(M/x) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_phase_rates
  let c := min (l/5) (l^2)
  have hc : 0<c := lt_min (by positivity) (by positivity)
  let M₀ := 4*(86*U+1)
  let M₁ := 16*(12*C+S)/c
  let M₂ := 48*C/c
  let M₃ := 8/c+48*C/c^2
  let M₄ := 48*C/c^3
  let M := M₀+M₁+M₂+M₃+M₄
  have hM₀ : 0<M₀ := by unfold M₀; positivity
  have hM₁ : 0≤ M₁ := by unfold M₁; positivity
  have hM₂ : 0≤ M₂ := by unfold M₂; positivity
  have hM₃ : 0≤ M₃ := by unfold M₃; positivity
  have hM₄ : 0≤ M₄ := by unfold M₄; positivity
  have hM : 0<M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  intro a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr t T x r P v K B
    hShift hP hSrc hLower hUpper hLarge
  let τ := Real.sqrt (n:ℝ)
  let Z := T*q^2
  let W := τ*q
  let e := M/x
  obtain ⟨hx,hLog,hLog',hq₀,hq₁,hW,hZ⟩ := R43_contact_twelfth_root_scale n q l U hn hq hl hLower hUpper hU
  change 1≤x at hx
  change Real.log T≤12*x at hLog'
  change x^4*q≤U at hq₁
  change (l/5)*x^2≤ W at hW
  change l^2*x^4≤ Z at hZ
  have hx₀ : 0<x := by linarith only [hx]
  have hW' := (mul_le_mul_of_nonneg_right (min_le_left (l/5) (l^2)) (sq_nonneg x)).trans hW
  have hZ' := (mul_le_mul_of_nonneg_right (min_le_right (l/5) (l^2)) (pow_nonneg hx₀.le 4)).trans hZ
  obtain ⟨H₁,H₂,H₃,H₄⟩ := R43_phase_decay_budgets_numeric x (Real.log T) W Z C S c hx hLog hLog' hC hS hc hW' hZ'
  have hqX : q≤U/x := by
    apply (le_div_iff₀ hx₀).2
    have H : x≤x^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : (1:ℕ)≤4)
    rw [mul_comm q x]
    exact (mul_le_mul_of_nonneg_right H hq.le).trans hq₁
  have hm (F : ℝ) (hF : F≤M) : F/x≤ e := div_le_div_of_nonneg_right hF hx₀.le
  have hGeo : 4*(86*q+1/x)≤ e := by
    have HA := hm M₀ (by unfold M; linarith only [hM₁,hM₂,hM₃,hM₄])
    unfold M₀ at HA
    have hE : 4*(86*(U/x)+1/x)=4*(86*U+1)/x := by ring
    refine (show 4*(86*q+1/x)≤4*(86*(U/x)+1/x) by linarith only [hqX]).trans ?_
    rwa [hE]
  have hT : 0<T := by unfold T t; positivity
  have hZ₀ : 0<Z := by unfold Z; positivity
  have hV : 16*(P*C*Real.log T+ |s t|)/(P*T*q^2)≤ e := by
    have eV : 16*(P*C*Real.log T+ |s t|)/(P*T*q^2)=16*(C*Real.log T+ |s t|/P)/Z := by
      unfold Z; field_simp [hT.ne',hP.ne',hq.ne'] <;> ring
    rw [eV]
    have H := mul_le_mul_of_nonneg_left (add_le_add (le_refl (C*Real.log T)) hSrc) (show (0:ℝ)≤16 by norm_num)
    exact ((div_le_div_of_nonneg_right H hZ₀.le).trans H₁).trans
      (hm M₁ (by unfold M; linarith only [hM₀,hM₂,hM₃,hM₄]))
  have hE₂ := H₂.trans (hm M₂ (by unfold M; linarith only [hM₀,hM₁,hM₃,hM₄]))
  have hE₃ := H₃.trans (hm M₃ (by unfold M; linarith only [hM₀,hM₁,hM₂,hM₄]))
  have hE₄ := H₄.trans (hm M₄ (by unfold M; linarith only [hM₀,hM₁,hM₂,hM₃]))
  have hSmall : e≤1/8 := by
    apply (div_le_iff₀ hx₀).2
    linarith only [hLarge]
  exact HC a q ℓ α (1/x) e n s hn ha hq hq' hscaled hCut hSkew hErr
    (by positivity) (by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hShift)
    (by unfold e; positivity) hSmall hP hGeo hV hE₂ hE₃ hE₄

#print axioms R43_uniform_contact_phase
end StrongMaximalEndpoint
