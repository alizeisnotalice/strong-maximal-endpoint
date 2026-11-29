import StrongMaximal.ChangedActionR43AdjacentPotential
import StrongMaximal.ChangedActionR43PredecessorQuotient

namespace StrongMaximalEndpoint

set_option maxHeartbeats 8500000 in
/-- Stability of the actual potential divided by the actual finite deficit,
at an adjacent layer and a displaced spatial argument. The same signed tilt
is used to estimate both, and no sign of the predecessor correction is assumed. -/
theorem R43_actual_adjacent_potential_deficit_ratio :
    ∃ C C₀ C₁ C₂ : ℝ, 0≤ C ∧ 0≤ C₀ ∧ 0≤ C₁ ∧ 0≤ C₂ ∧
      ∀ (a μ q x ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0< N → 0< n → 0≤ a → μ=1+Real.exp (-μ) →
      0< q → q≤1/12 → |(1+q)*a|≤3 → 2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let y := saddleMean a (-q)
      let r := T*y+x
      let R := ((t+1:ℕ):ℝ)*y
      let c := halfNormalFloor/56
      let P := α*(actionP a/8)
      let A := R43_trueDeficit a N (t+1) R
      let A' := R43_trueDeficit a N t r
      let U := R41_poissonPotential a ℓ α s (t+1) R
      let U' := R41_poissonPotential a ℓ α s t r
      let D := (C/τ^3)*(|x|+11)+((C/τ^3)/2)*(x^2+10)
      let E := (C/τ^3)*(|x|+11)
      let D₀ := (C₀/τ^3)*(|x|+11)+((C₀/τ^3)/2)*(x^2+10)
      let E₀ := (C₁/(n:ℝ))*(|x|+11)
      let v := D*τ/c
      let u := (D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)))*8*τ*q/c
      let M := P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+
        P*Real.log T*(2*(E₀+C₂*D₀)*τ/c)+P*C₂/(T+1)+ |s t-s (t+1)|
      0≤ P → |U/A|≤1 → R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2)≤1/2 →
      v≤1/2 → D₀≤c/(2*τ) → 2*(u+v)≤1/2 →
      0< A' ∧ |U'/A'-U/A|≤2*(8*q*M+2*(u+v)) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_adjacent_deficit_ratio_rates
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,HJ⟩ := R43_actual_adjacent_auxiliary_ratio_rates
  refine ⟨C,C₀,C₁,C₂,hC,hC₀,hC₁,hC₂,?_⟩
  intro a μ q x ℓ α N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T τ y r R c P A A' U U' D E D₀ E₀ v u M hP hQ hM hv hD₀ hε
  let f := R41_referenceDensity a (t+1) R
  let f' := R41_referenceDensity a t r
  let J := R36_actualPairFullDensity a (n+13) r/f'
  let J' := R36_actualPairFullDensity a (n+14) R/f
  obtain ⟨hf',hf,hh,hRat⟩ := HC a μ q x N n hN ha hμ hq hq' hscaled hGate
    hCut hSkew hErr hM hv
  change 0< f' at hf'
  change 0< f at hf
  change (1/8:ℝ)/q≤ A/f at hh
  change |(A'/f')/(A/f)-1|≤2*(u+v) at hRat
  obtain ⟨hJ',hJ⟩ := HJ a q x n hn hq hq' hscaled hCut hSkew hErr hD₀
  change |J'|≤ C₂ at hJ'
  change |J-J'|≤2*(E₀+C₂*D₀)*τ/c at hJ
  have ht : n+13+3=t := by unfold t; omega
  have hn' : n+13+1=n+14 := by omega
  have hB := R43_actual_adjacent_potential_shift a ℓ α y x (n+13) s ha hP
  dsimp only at hB
  simp only [ht,hn'] at hB
  have hB' : |U'/f'-U/f|≤ P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+
      P*Real.log T* |J-J'|+P* |J'| /(T+1)+ |s t-s (t+1)| :=
    hB hf'.ne' hf.ne'
  have hT : 1≤ T := by unfold T t; exact_mod_cast (show 1≤ n+16 by omega)
  have hL : 0≤ Real.log T := Real.log_nonneg hT
  have hT' : 0≤ T+1 := by linarith only [hT]
  have hJ₁ := mul_le_mul_of_nonneg_left hJ (mul_nonneg hP hL)
  have hJ₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hP) hT'
  have hBound : |U'/f'-U/f|≤ M := by
    refine hB'.trans ?_
    unfold M
    exact add_le_add (add_le_add (add_le_add le_rfl hJ₁) hJ₂) le_rfl
  have e : (U/f)/(A/f)=U/A := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc
      _ = (U * A⁻¹) * (f⁻¹ * f) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hf.ne',mul_one]
  have e' : (U'/f')/(A'/f')=U'/A' := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc
      _ = (U' * A'⁻¹) * (f'⁻¹ * f') := by ring
      _ = _ := by rw [inv_mul_cancel₀ hf'.ne',mul_one]
  have H := R43_predecessor_ratio_numeric (A/f) (A'/f') (U/f) (U'/f')
    (1/8) q (2*(u+v)) M 1 (by norm_num) hq hh (by norm_num) hε hRat hBound (by rw [e]; exact hQ)
  rw [e,e'] at H
  refine ⟨by simpa only [zero_mul] using (lt_div_iff₀ hf').mp H.1,H.2.trans_eq ?_⟩
  ring

#print axioms R43_actual_adjacent_potential_deficit_ratio
end StrongMaximalEndpoint
