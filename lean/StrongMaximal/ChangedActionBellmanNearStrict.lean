import StrongMaximal.ChangedActionBellmanEq17
import StrongMaximal.ChangedActionPoissonCubic

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def R41_nearCubicFloor : ℝ :=
  11/12*(1/(8*(1+Real.exp 3)))*(1/2)^2

set_option maxHeartbeats 850000 in
/-- Strictly negative actual Bellman log ratio for every nearby action in
the matched saddle band, with the exact finite-horizon payoff. -/
theorem R41_actual_near_strict (α S K K₀ K₁ : ℝ)
    (hα : 1<α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) (hK₁ : 0≤K₁) :
    ∃ G A B E : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 0≤E ∧
    ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n → n+17≤N → θ≤1/166 →
      ℓ=matchedEll a → 0≤actionMean a-a → (K₀+K₁)*θ≤1 → E*θ≤1 →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      0≤μ → μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → |c-a|≤K₁*θ → |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      (5*A)*θ^2≤1/6 → B*θ^2≤((11/12:ℝ)*(1/4))/2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) ≤
      -((α-1)*R41_nearCubicFloor/2)*θ^3 := by
  obtain ⟨G₀,A,B,C,hG₀,hA,hB,hC,hNear⟩ :=
    R41_equation16_actual_near α S K K₀ K₁ (by linarith) hS hK hK₀ hK₁
  obtain ⟨C₁,hC₁,hCub⟩ := R41_equation17_actual (K₀+K₁) (by positivity)
  let δ := R41_nearCubicFloor
  have hδ : 0<δ := by unfold δ R41_nearCubicFloor; positivity
  let M := (α-1)*δ
  have hM : 0<M := mul_pos (sub_pos.mpr hα) hδ
  let G := max G₀ (4*C/M)
  let E := 4*(C+C₁)/M
  refine ⟨G,A,B,E,hG₀.trans (le_max_left _ _),hA,hB,by unfold E; positivity,?_⟩
  intro a c ℓ θ μ s N n hN ha ha3 hc hθ hθ2 hn hNn hθs hℓ hb hKθ hE
    hs hs0 hsS hm hμ haμ hca hMatch hCut hSkew hErr hWidth hG hScale hSize hShort hLong t r
  subst ℓ
  have hcμ : |c-μ|≤(K₀+K₁)*θ := by
    rw [show c-μ=(c-a)+(a-μ) by ring]
    exact (abs_add_le _ _).trans (by linarith only [haμ,hca])
  have haμ' : |a-μ|≤(K₀+K₁)*θ := by
    linarith only [haμ,mul_nonneg hK₁ hθ.le]
  have hEq := hNear a c (matchedEll a) θ μ s N n hN ha ha3 hc hθ hθ2 hn hNn
    hs hs0 hsS hm hμ haμ hca hMatch hCut hSkew hErr hWidth
    ((le_max_left _ _).trans hG) hScale hSize hShort hLong
  have hCubic := hCub a c θ μ hμ hθ (by linarith) hKθ haμ' hcμ
  have hd := R41_true_poisson_cubic ha ha3 hθ.le hθs hb
  have hMgf : Real.log (actionMGF c θ/actionMGF a θ).toReal ≤
      exactSaddleCorrection a θ+C₁*θ^4 := by
    have hNeg : -actionP μ/8*(μ*θ-2*(c-μ))^2*θ≤0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [actionP_pos μ]) (sq_nonneg _)) hθ.le
    linarith only [hCubic,hNeg]
  have hE' : (C+C₁)*θ≤M/4 := by
    unfold E at hE
    rw [div_mul_eq_mul_div] at hE
    have H := (div_le_iff₀ hM).mp hE
    nlinarith only [H]
  apply R41_near_absorb hθ (show 0<(t:ℝ) by unfold t; positivity) hδ hα
      (show δ*θ^3≤exactSaddleCorrection a θ from hd) hC hC₁ hE'
      ((le_max_right _ _).trans hG)
  exact hEq.trans (by unfold exactSaddleCorrection at hMgf ⊢; linarith only [hMgf])

#print axioms R41_actual_near_strict
end StrongMaximalEndpoint
