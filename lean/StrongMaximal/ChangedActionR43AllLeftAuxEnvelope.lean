import StrongMaximal.ChangedActionR43AllLeftReferenceEnvelope

namespace StrongMaximalEndpoint

set_option maxHeartbeats 7600000 in
/-- An auxiliary numerator bound on the entire left tail. It does not
divide by the predecessor reference density, which may be zero. -/
theorem R43_all_left_predecessor_aux_envelope :
    ∃ C : ℝ, 0≤C ∧ ∀ (a μ q z : ℝ) (N n : ℕ),
      0≤a → μ=1+Real.exp (-μ) → 0<N → 0<n → 0<q → q≤1/12 →
      1≤(N:ℝ)*q → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      |R36_actualPairFullDensity a (n+13) (R-z)|≤ C*f*Real.exp (-q*z+q*y) := by
  obtain ⟨M,hM,HM⟩ := R43_signed_aux_common_scale
  let c := halfNormalFloor/56
  have hc : 0<c := by unfold c; positivity [halfNormalFloor_pos]
  refine ⟨100*M/c,by positivity,?_⟩
  intro a μ q z N n ha hμ hN hn hq hq' hGate hscaled hCut hSkew hErr t y R f
  let T := (t:ℝ)
  let τ := Real.sqrt T
  let θ := -q
  let x := y-z
  let p := tiltedActionP a θ
  let L := (1-θ)⁻¹^2
  let W := a^2*p*(1-p)
  let g₁ := R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 x
  let g₂ := R41_auxPhysicalDensity a θ (n+15) (n+14) t a x
  let J := L*g₁+W*g₂
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  have hθ' : -1≤θ := by unfold θ; linarith only [hq']
  have hscaled' : |(1-θ)*a|≤3 := by simpa only [θ,sub_neg_eq_add] using hscaled
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast hn
  have hτ : 0<τ := by unfold τ T t; positivity
  have hL : 0≤ L := sq_nonneg _
  have hL' : L≤1 := by
    have hw : 1≤1-θ := by unfold θ; linarith only [hq]
    have h : (1-θ)⁻¹≤1 := by
      simpa only [one_div,inv_one] using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) hw
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  have ha' : a≤3 := by
    have ha₀ : 0≤(1+q)*a := by positivity
    rw [abs_of_nonneg ha₀] at hscaled
    nlinarith only [hscaled,mul_nonneg hq.le ha]
  have hp : 0≤p := tiltedActionP_nonneg _ _
  have hp' : p≤1 := tiltedActionP_le_one _ _
  have hW : 0≤W := by unfold W; positivity [sub_nonneg.mpr hp']
  have hW' : W≤9 := by
    have hA : a^2≤9 := by
      have h := pow_le_pow_left₀ ha ha' 2
      norm_num at h
      exact h
    have hP : p*(1-p)≤1 := by nlinarith only [hp',sq_nonneg p]
    have H := mul_le_mul hA hP (mul_nonneg hp (sub_nonneg.mpr hp')) (by norm_num : (0:ℝ)≤9)
    unfold W
    linarith only [H]
  have hτn : τ≤5*Real.sqrt (n:ℝ) := by
    have h₁ : 1≤(n:ℝ) := by exact_mod_cast hn
    unfold τ
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hn₀.le]
    unfold T t
    push_cast
    linarith only [h₁]
  have normBd (m : ℕ) (hm : n≤ m) (v : ℝ)
      (H : |Real.sqrt (m:ℝ)*v|≤M) : |v|≤5*M/τ := by
    have hmn : (n:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    have hl : Real.sqrt (n:ℝ)≤Real.sqrt (m:ℝ) := Real.sqrt_le_sqrt hmn
    have hτm : τ≤5*Real.sqrt (m:ℝ) :=
      hτn.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at H
    have B := mul_le_mul_of_nonneg_right hτm (abs_nonneg v)
    have B' := mul_le_mul_of_nonneg_left H (show (0:ℝ)≤5 by norm_num)
    apply (le_div_iff₀ hτ).2
    nlinarith only [B,B']
  have hg₁ : |g₁|≤5*M/τ := by
    refine normBd (n+2) (by omega) g₁ ?_
    have H := HM a θ 0 x (n+2) t hscaled' hθ' hθ (by omega) 0 (by decide)
    simpa only [iteratedDeriv_zero,zero_add,pow_one,show n+2+15=n+17 by omega,
      show n+2+14=n+16 by omega] using H
  have hg₂ : |g₂|≤5*M/τ := by
    apply normBd n le_rfl
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using HM a θ a x n t hscaled' hθ' hθ hn 0 (by decide)
  have hJ : |J|≤50*M/τ := by
    unfold J
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hL,abs_of_nonneg hW]
    have H := add_le_add (mul_le_mul hL' hg₁ (abs_nonneg _) (by norm_num))
      (mul_le_mul hW' hg₂ (abs_nonneg _) (by norm_num))
    exact H.trans_eq (by ring)
  have H := (R43_all_left_predecessor_reference_envelope a μ q z N n ha hμ hN hq hq'
    hGate hscaled hCut hSkew hErr).2.1 J (50*M) (by positivity) hJ
  have e := R36_actual_auxiliary_from_centered a θ hθ (n+13) x
  have et : n+13+3=t := by unfold t; omega
  simp only [et,show n+13+4=n+17 by omega,show n+13+2=n+15 by omega,
    show n+13+1=n+14 by omega] at e
  change R36_actualPairFullDensity a (n+13) ((t:ℝ)*y+x)=
    (actionMGF a (-q)^t*weightExp (-θ*((t:ℝ)*y))).toReal*Real.exp (-θ*x)*J at e
  have er : (t:ℝ)*y+x=R-z := by unfold R x; push_cast; ring
  have ex : -θ*x= -q*z+q*y := by unfold θ x; ring
  have eA : -θ*((t:ℝ)*y)=q*(t:ℝ)*y := by unfold θ; ring
  rw [er,ex,eA] at e
  rw [e]
  exact H.trans_eq (by ring)

#print axioms R43_all_left_predecessor_aux_envelope
end StrongMaximalEndpoint
