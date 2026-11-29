import StrongMaximal.ChangedActionR43AdjacentPotentialBudget
import StrongMaximal.ChangedActionR43ShortStepSaddle

namespace StrongMaximalEndpoint

set_option maxHeartbeats 12000000 in
/-- Uniform quotient and predecessor-sign estimates for the actual short
window. The vanishing contact error is measured against the true buffer d;
the quotient bound itself holds on both the contact and noncontact bands. -/
theorem R43_actual_short_window_predecessor_quotient
    (K D U₀ S P₀ : ℝ) (hK : 0≤K) (hD : 0≤D) (hU₀ : 0≤U₀) (hS : 0≤S) (hP₀ : 0≤P₀) :
    ∃ B : ℝ, 0≤ B ∧ ∀ (a μ q x ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0< N → 0< n → 0≤ a → μ=1+Real.exp (-μ) →
      0< q → q≤1/12 → |(1+q)*a|≤3 → 2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let w := T^((1:ℝ)/24)
      let y := saddleMean a (-q)
      let r := T*y+x
      let R := ((t+1:ℕ):ℝ)*y
      let P := α*(actionP a/8)
      let A := R43_trueDeficit a N (t+1) R
      let A' := R43_trueDeficit a N t r
      let Q := R41_poissonPotential a ℓ α s (t+1) R/A
      let Q' := R41_poissonPotential a ℓ α s t r/A'
      0≤P → P≤P₀ → |Q|≤1 → R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2)≤1/2 →
      B/w^11≤1/2 → w^12≤T*q → w^8*q≤U₀ → |x|≤K*w →
      |y-ℓ|≤D*q → |s t-s (t+1)|≤S/w^3 →
      0<A' ∧ |Q'-Q|≤B/w^11 ∧
      (∀ ν : ℝ, 0<ν → ν≤10 → 1/2≤Q →
        let d := Q/(T*ν*q^2)
        let δ := 20*U₀^2*B/w^3
        |Q'-Q|≤δ*d ∧ -(δ*d)≤1-Q') := by
  obtain ⟨C,C₀,C₁,C₂,hC,hC₀,hC₁,hC₂,H⟩ := R43_actual_adjacent_potential_deficit_ratio
  let c := halfNormalFloor/56
  let X := K+11+(K^2+10)/2
  let Y := K+11
  let V := 34*X+32*Y
  let c₁ := (C/c)*V
  let c₂ := (C₀/c)*V
  let M₀ := 2*D*U₀*K+K^2+(D*U₀)^2
  let M₁ := 48*(17*C₁*Y+C₂*C₀*X)/c
  let B₀ := U₀*(P₀*M₀+P₀*M₁+P₀*C₂+S)
  let B := 16*B₀+2*c₁+c₂
  have hc : 0<c := by unfold c; positivity [halfNormalFloor_pos]
  have hc₁ : 0≤c₁ := by unfold c₁ V X Y; positivity
  have hc₂ : 0≤c₂ := by unfold c₂ V X Y; positivity
  have hM₀ : 0≤M₀ := by unfold M₀; positivity
  have hM₁ : 0≤M₁ := by unfold M₁ X Y; positivity
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  have hB : 0≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro a μ q x ℓ α N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T w y r R P A A' Q Q' hP hP' hQ hM hSmall hLower hUpper hx hy hs
  have hT : 1≤T := by unfold T t; exact_mod_cast (show 1≤n+16 by omega)
  have hT₀ : 0≤ T := by linarith only [hT]
  have hw : 1≤w := Real.one_le_rpow hT (by norm_num)
  have hw₀ : 0<w := by linarith only [hw]
  have hT' : T≤17*(n:ℝ) := by
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    unfold T t
    push_cast
    linarith only [hn']
  have he : w^24=T := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀,show (1:ℝ)/24*(24:ℕ)=1 by norm_num,Real.rpow_one]
  let τ := Real.sqrt T
  have hτ : 0<τ := by unfold τ; exact Real.sqrt_pos.2 (by linarith only [hT])
  have hτ₂ : τ^2=T := Real.sq_sqrt hT₀
  have hτ' : τ=w^12 := by
    unfold τ
    rw [← he,show w^24=(w^12)^2 by ring,Real.sqrt_sq (by positivity : 0≤w^12)]
  have hL : Real.log T≤24*w := by
    have E := Real.log_le_rpow_div hT₀ (show (0:ℝ)<1/24 by norm_num)
    change Real.log T≤w/(1/24) at E
    linarith only [E]
  have hn' : 0<(N:ℝ) := by exact_mod_cast hN
  have hGate' : 2≤(N:ℝ)*q := by linarith only [hGate,hq]
  let F := fun k : ℝ => (k/τ^3)*(|x|+11)+((k/τ^3)/2)*(x^2+10)
  let G := fun k : ℝ => (k/τ^3)*(|x|+11)
  let v := fun k : ℝ => F k*τ/c
  let u := fun k : ℝ => (F k*(1/q+1/((N:ℝ)*q^2))+
    G k*(1/q^2+2/((N:ℝ)*q^3)))*8*τ*q/c
  have h₁ : 2*(u C+v C)≤c₁/w^11 := R43_adjacent_deficit_budget_window C c w τ q N x T K
    hC hc hw hτ hq hn' hGate' hτ₂ he hLower hK hx
  have h₂ : 2*(u C₀+v C₀)≤c₂/w^11 := R43_adjacent_deficit_budget_window C₀ c w τ q N x T K
    hC₀ hc hw hτ hq hn' hGate' hτ₂ he hLower hK hx
  have hv₀ (k : ℝ) (hk : 0≤k) : 0≤v k := by unfold v F; positivity
  have hu₀ (k : ℝ) (hk : 0≤k) : 0≤u k := by unfold u F G; positivity
  have hε₁ : 2*(u C+v C)≤1/2 := h₁.trans
    ((div_le_div_of_nonneg_right (show c₁≤B by unfold B; linarith only [hB₀,hc₁,hc₂]) (by positivity)).trans hSmall)
  have hε₂ : 2*(u C₀+v C₀)≤1/2 := h₂.trans
    ((div_le_div_of_nonneg_right (show c₂≤B by unfold B; linarith only [hB₀,hc₁]) (by positivity)).trans hSmall)
  have hv : v C≤1/2 := by linarith only [hε₁,hu₀ C hC,hv₀ C hC]
  have hv' : F C₀≤c/(2*τ) := by
    have h := (div_le_iff₀ hc).1 (show v C₀≤1/2 by linarith only [hε₂,hu₀ C₀ hC₀,hv₀ C₀ hC₀])
    apply (le_div_iff₀ (show 0<2*τ by positivity)).2
    change F C₀*τ≤(1/2:ℝ)*c at h
    linarith only [h]
  let E₀ := (C₁/(n:ℝ))*(|x|+11)
  let M := P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+
      P*Real.log T*(2*(E₀+C₂*F C₀)*τ/c)+P*C₂/(T+1)+ |s t-s (t+1)|
  have hMP : q*M≤U₀*(P*M₀+P*M₁+P*C₂+S)/w^11 :=
    R43_adjacent_potential_budget_window C₀ C₁ C₂ c w q T n τ x y ℓ P K D U₀ S (Real.log T)
      (s t-s (t+1)) hC₀ hC₁ hC₂ hc hw hq hP hK hD hU₀ hS (Real.log_nonneg hT)
      hL he.symm hτ' hT' hx hy hUpper hs
  have hMB : q*M≤B₀/w^11 := by
    refine hMP.trans ?_
    unfold B₀
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hP' hM₀) (mul_le_mul_of_nonneg_right hP' hM₁))
      (mul_le_mul_of_nonneg_right hP' hC₂)) le_rfl) hU₀
  have hActual : 0<A' ∧ |Q'-Q|≤2*(8*q*M+2*(u C+v C)) :=
    H a μ q x ℓ α N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr hP hQ hM hv hv' hε₁
  have hQ' : |Q'-Q|≤B/w^11 := by
    have H' := div_nonneg hc₂ (show 0≤w^11 by positivity)
    have e : B/w^11=16*(B₀/w^11)+2*(c₁/w^11)+c₂/w^11 := by unfold B; ring
    rw [e]
    linarith only [hActual.2,h₁,hMB,H']
  refine ⟨hActual.1,hQ',?_⟩
  intro ν hν hν' hQhalf d δ
  have Hd : |Q'-Q|≤δ*d :=
    R43_adjacent_window_contact_scale w q T Q ν U₀ B (|Q'-Q|)
      hw hq hν hν' hU₀ hB he hQhalf hUpper hQ'
  exact ⟨Hd,R43_predecessor_sign_from_ratio Q Q' d δ ((abs_le.mp hQ).2) Hd⟩

#print axioms R43_actual_short_window_predecessor_quotient
end StrongMaximalEndpoint
