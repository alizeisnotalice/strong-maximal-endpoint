import StrongMaximal.ChangedActionMiddleAbsorb

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 5200000 in
theorem R41_actual_middle_strict (α S K K₀ : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) :
    ∃ G A B Q : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 1≤Q ∧
    ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      0≤μ → μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → Q*θ≤ |c-μ| → |c-μ|≤1 → |saddleMean a 0-ℓ|≤K*θ →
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
      -(5/18*actionP 3/4)*θ*|c-μ|^2 := by
  obtain ⟨G,A,B,U,F,hG,hA,hB,hU,hF,hStep⟩ := R41_equation16_action_distance α S K hα hS hK
  let q := 5/18*actionP 3
  let L := R41_payoffConst
  let P := R41_doobMomentPolyConst
  let J := R41_doobMomentTransportConst
  let M := changedActionMomentConst
  have hq : 0<q := by unfold q; positivity [actionP_pos 3]
  have hL : 0≤L := R41_payoffConst_nonneg
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hJ : 0≤J := R41_doobMomentTransportConst_nonneg
  have hM : 0≤M := changedActionMomentConst_pos.le
  let H := (16+30*M)*L+2*U*J+U*(18*P+J)
  let C := H+32*U+2*K₀^2+152+2107+F
  have hH : 0≤H := by unfold H; positivity
  have hC : 0≤C := by unfold C; positivity
  let Q := max (max 1 K₀) (8*C/q)
  refine ⟨max G (8*C/q),A,B,Q,hG.trans (le_max_left _ _),hA,hB,
    (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn hs hs0 hsS hm hμ hax hQ hd
    hMatch hCut hSkew hErr hWidth hGate hScale hSize hShort hLong t r
  let d := |c-μ|
  let x := |a-μ|
  let T := (t:ℝ)
  have hT : 0<T := by unfold T t; positivity
  have hθ1 : θ≤1 := by linarith
  have hxd : x≤d := hax.trans ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hθ.le).trans hQ)
  have hθd : θ≤d := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right ((le_max_left (1:ℝ) K₀).trans (le_max_left _ (8*C/q))) hθ.le).trans hQ
  have hd0 : 0≤d := hθ.le.trans hθd
  have hSlope : 8*C*θ≤q*d := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right (max 1 K₀) (8*C/q)) hθ.le).trans hQ
    have E := (div_le_iff₀ hq).mp (show (8*C*θ)/q≤d by rw [div_mul_eq_mul_div] at hh; exact hh)
    linarith only [E]
  have hTilt : 8*C*θ≤q := hSlope.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hq.le)
  have hm2 : μ≤2 := by
    have E := Real.exp_le_exp.mpr (neg_nonpos.mpr hm)
    rw [Real.exp_zero] at E
    linarith
  have hc3 : c≤3 := by linarith only [le_abs_self (c-μ),hd,hm2]
  have hsD (b : ℝ) (hb : 0≤b) (hb' : b≤3) (hd' : |b-μ|≤d) :
      |(1-θ)*b-μ|≤4*d := by
    rw [show (1-θ)*b-μ=(b-μ)-θ*b by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hθ.le hb)]
    linarith only [hd',mul_le_mul_of_nonneg_left hb' hθ.le,hθd]
  have hδ : |c-a|≤2*d := by
    rw [show c-a=(c-μ)-(a-μ) by ring]
    exact (abs_sub _ _).trans (by change d+x≤2*d; linarith)
  have hStepRaw := hStep a c ℓ θ μ (4*d) s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn hs hs0 hsS hm hμ
    (by positivity) (hsD a ha0 ha3 hxd) (hsD c hc0 hc3 le_rfl) hMatch hCut hSkew hErr hWidth
    ((le_max_left _ _).trans hGate) hScale hSize hShort hLong
  have hMG := R41_middle_MGF_mixed hμ hθ.le (by linarith) hxd hd
  dsimp only at hStepRaw hMG
  let E := (2*(4*d)*(L/(T*θ))+15*M*(L/T))*|c-a| +
      U*θ^2*((4*(4*d)+J/(T*θ))*|c-a|)+
      (U*θ/T/2)*((18*P+J)*|c-a|)+F*θ^4
  have hStep' : E ≤ (16*d* (L/(T*θ))+30*M*(L/T))*d+
      U*θ^2*((16*d+J/(T*θ))*(2*d))+
      (U*θ/T/2)*((18*P+J)*(2*d))+F*θ^4 := by
    have H' := mul_le_mul_of_nonneg_left hδ
      (show 0≤2*(4*d)*(L/(T*θ))+15*M*(L/T) by positivity)
    have P' := mul_le_mul_of_nonneg_left hδ (show 0≤U*θ^2*(4*(4*d)+J/(T*θ)) by positivity)
    have Q' := mul_le_mul_of_nonneg_left hδ (show 0≤(U*θ/T/2)*(18*P+J) by positivity)
    unfold E
    have HH := add_le_add (add_le_add H' P') Q'
    nlinarith only [HH]
  have hq1 : θ*d/T≤d^2/(T*θ) := by
    have e1 : θ^2≤d := by
      have h := mul_le_mul_of_nonneg_right hθ1 hθ.le
      linarith only [h,hθd]
    have hh := mul_le_mul_of_nonneg_left e1 hd0
    apply (le_div_iff₀ (mul_pos hT hθ)).mpr
    calc
      _ = θ^2*d := by field_simp <;> ring
      _ ≤ _ := by nlinarith only [hh]
  have hq2 : d/T≤d^2/(T*θ) := by
    apply (le_div_iff₀ (mul_pos hT hθ)).mpr
    calc
      _ = θ*d := by field_simp <;> ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hθd hd0]
  have hBudget : E≤ H*(d^2/(T*θ))+32*U*(θ^2*d^2)+F*θ^4 := by
    refine hStep'.trans ?_
    have he : (16*d*(L/(T*θ))+30*M*(L/T))*d+
        U*θ^2*((16*d+J/(T*θ))*(2*d))+(U*θ/T/2)*((18*P+J)*(2*d))+F*θ^4 =
        16*L*(d^2/(T*θ))+30*M*L*(d/T)+
        (2*U*J+U*(18*P+J))*(θ*d/T)+32*U*(θ^2*d^2)+F*θ^4 := by
      field_simp
      <;> ring
    rw [he]
    have g₁ := mul_le_mul_of_nonneg_left hq2 (show 0≤30*M*L by positivity)
    have g₂ := mul_le_mul_of_nonneg_left hq1 (show 0≤2*U*J+U*(18*P+J) by positivity)
    unfold H
    nlinarith only [g₁,g₂]
  have hBound : 2*θ*x^2≤(2*K₀^2)*θ^3 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hax 2) (show 0≤2*θ by positivity)
    nlinarith only [hh]
  have hThird : (181/3:ℝ)*θ^3*d≤(181/3:ℝ)*θ^2*d := by
    have hh := mul_le_mul_of_nonneg_left hθ1 (show 0≤(181/3:ℝ)*θ^2*d by positivity)
    nlinarith only [hh]
  have hX := R41_middle_absorb hq hC hθ hθd hθ1 hT hSlope hTilt ((le_max_right _ _).trans hGate)
    (X:=Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
      R41_expPhasePayoff a ℓ α s N (t+1) r).toReal))
  apply hX
  let X := Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
      R41_expPhasePayoff a ℓ α s N (t+1) r).toReal)
  have hStepE : X ≤ Real.log (actionMGF c θ/actionMGF a θ).toReal+E := by
    dsimp [X,E,T,t,r,L,M,J,P]
    linarith only [hStepRaw]
  change Real.log (actionMGF c θ/actionMGF a θ).toReal≤
    -q*θ*d^2+2*θ*x^2+91*θ^2*d+(181/3:ℝ)*θ^3*d+2107*θ^4 at hMG
  have hMain : X ≤ -q*θ*d^2+(2*K₀^2)*θ^3+152*(θ^2*d)+(32*U)*(θ^2*d^2)+H*(d^2/(T*θ))+(2107+F)*θ^4 := by
    have hd' := mul_nonneg (sq_nonneg θ) hd0
    nlinarith only [hStepE,hMG,hBudget,hBound,hThird,hd']
  refine hMain.trans ?_
  have h1 := mul_le_mul_of_nonneg_right (show 2*K₀^2≤C by unfold C; nlinarith) (show 0≤θ^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 152≤C by unfold C; nlinarith [sq_nonneg K₀]) (show 0≤θ^2*d by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show 32*U≤C by unfold C; nlinarith [sq_nonneg K₀]) (show 0≤θ^2*d^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show H≤C by unfold C; nlinarith [sq_nonneg K₀]) (show 0≤d^2/(T*θ) by positivity)
  have h5 := mul_le_mul_of_nonneg_right (show 2107+F≤C by unfold C; nlinarith [sq_nonneg K₀]) (show 0≤θ^4 by positivity)
  nlinarith only [h1,h2,h3,h4,h5]

#print axioms R41_actual_middle_strict
end StrongMaximalEndpoint
