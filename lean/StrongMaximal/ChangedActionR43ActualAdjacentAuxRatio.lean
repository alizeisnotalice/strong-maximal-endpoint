import StrongMaximal.ChangedActionR43AdjacentAuxNumerator
import StrongMaximal.ChangedActionR43AdjacentDeficitRatio

namespace StrongMaximalEndpoint

set_option maxHeartbeats 7100000 in
theorem R43_actual_adjacent_auxiliary_ratio_rates :
    ∃ C₀ C₁ C₂ : ℝ, 0≤ C₀ ∧ 0≤ C₁ ∧ 0≤ C₂ ∧ ∀ (a q x : ℝ) (n : ℕ),
      0< n → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let y := saddleMean a (-q)
      let r := T*y
      let R := ((t+1:ℕ):ℝ)*y
      let c := halfNormalFloor/56
      let D := (C₀/τ^3)*(|x|+11)+((C₀/τ^3)/2)*(x^2+10)
      let E := (C₁/(n:ℝ))*(|x|+11)
      let J := R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
      let J' := R36_actualPairFullDensity a (n+14) R/R41_referenceDensity a (t+1) R
      D≤ c/(2*τ) → |J'|≤ C₂ ∧ |J-J'|≤2*(E+C₂*D)*τ/c := by
  obtain ⟨C₀,hC₀,HC₀⟩ := R43_actual_adjacent_signed_numerator
  obtain ⟨C₁,hC₁,HC₁⟩ := R43_actual_adjacent_aux_numerator
  obtain ⟨C₂,hC₂,HC₂⟩ := R43_actual_auxiliary_ratio_rates
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro a q x n hn hq hq' hscaled hCut hSkew hErr t T τ y r R c D E J J' hD
  let θ := -q
  let w := 1-θ
  let p := tiltedActionP a θ
  let L := w⁻¹^2
  let W := a^2*p*(1-p)
  let g := actualCenteredTiltedDensity a θ (n+15)
  let G := actualCenteredTiltedDensity a θ (n+16)
  let F := L*R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 x+
    W*R41_auxPhysicalDensity a θ (n+15) (n+14) t a x
  let F' := L*R41_auxPhysicalDensity a θ (n+18) (n+17) (t+1) 0 0+
    W*R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) a 0
  let τ' := Real.sqrt ((t+1:ℕ):ℝ)
  have hT : 1≤ T := by unfold T t; exact_mod_cast (show 1≤ n+16 by omega)
  have hτ : 0<τ := by unfold τ T t; positivity
  have hτ' : 0<τ' := by unfold τ' t; positivity
  have hc : 0< c := by unfold c; positivity [halfNormalFloor_pos]
  have eT : n+1+16=t+1 := by unfold t; omega
  have hle : T≤((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t≤ t+1 by omega)
  have hBig : τ'≤2*τ := by
    unfold τ' τ
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤ T)]
    have e : ((t+1:ℕ):ℝ)=T+1 := by unfold T; push_cast; rfl
    rw [e]
    nlinarith only [hT]
  have hCut' : (16:ℝ)^6≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hCut.trans hle
  have hSkew' : (43:ℝ)^2≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hSkew.trans hle
  have hErr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [eT]
    exact hErr.trans (mul_le_mul_of_nonneg_left hle (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hg : c/τ≤ G 0 := by
    have H := (R43_signed_centered_bounds a q (n+1) hq hq' hscaled hCut' hSkew' hErr').2.1
    simp only [show n+1+15=n+16 by omega,eT] at H
    change halfNormalFloor/28/τ'≤ G 0 at H
    refine LE.le.trans ?_ H
    have H' := div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos] : 0≤ halfNormalFloor/28)
      hτ' hBig
    exact (show c/τ=halfNormalFloor/28/(2*τ) by unfold c; ring).le.trans H'
  have hg₀ : 0< G 0 := (by positivity : 0< c/τ).trans_le hg
  have hD' : D≤ G 0/2 := by
    have e : c/(2*τ)=(c/τ)/2 := by ring
    rw [e] at hD
    exact hD.trans (div_le_div_of_nonneg_right hg (by norm_num))
  have e : J=F/g x := congrFun (R43_actual_aux_ratio_fixed_tilt a q n hq) x
  have e' : J'=F'/G 0 := by
    have h := congrFun (R43_actual_aux_ratio_fixed_tilt a q (n+1) hq) 0
    simp only [add_zero,eT,show n+1+13=n+14 by omega,show n+1+17=n+18 by omega,
      show n+1+15=n+16 by omega,show n+1+14=n+15 by omega] at h
    exact h
  have hR : |F'/G 0|≤ C₂ := by
    rw [← e']
    have H := HC₂ a q (n+1) (by omega) hq hq' hscaled hCut' hSkew' hErr' 0 (by decide)
    simpa only [pow_zero,one_mul,iteratedDeriv_zero,add_zero,eT,show n+1+13=n+14 by omega] using H
  have hG : |g x-G 0|≤ D := (HC₀ a q x 0 n hq hq' hscaled hCut hSkew hErr).1
  have hF : |F-F'|≤ E := HC₁ a q x n hn hq.le hq' hscaled
  have h := (R43_auxiliary_ratio_shift_numeric F' F (G 0) (g x) D E C₂ hg₀ hD' hG hF hR).2
  refine ⟨by rw [e']; exact hR,?_⟩
  rw [e,e']
  refine h.trans ?_
  have hD₀ : 0≤ D := (abs_nonneg _).trans hG
  have hE₀ : 0≤ E := (abs_nonneg _).trans hF
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0< c/τ) hg).trans_eq ?_
  field_simp [hc.ne',hτ.ne'] <;> ring

#print axioms R43_actual_adjacent_auxiliary_ratio_rates
end StrongMaximalEndpoint
