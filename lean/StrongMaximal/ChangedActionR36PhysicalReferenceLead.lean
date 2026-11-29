import StrongMaximal.ChangedActionR36MatchedScale

namespace StrongMaximalEndpoint
open MeasureTheory

set_option maxHeartbeats 9500000 in
/-- The physical density-normalized reference action error is O(ρ²), with
the exact finite-terminal b*Q/N term outside the error. -/
theorem R36_physical_tube_reference_lead :
    ∃ C : ℝ, 0≤C ∧
    ∀ (a μ θ η ρ : ℝ) (N n : ℕ),
      0≤a → a≤3 → μ=1+Real.exp (-μ) → 0<N → 0<n → n+16≤N →
      |θ|≤1/12 → |η|≤1/12 → η≤3/64 → θ≤η →
      |(1-η)*a|≤3 → |(1-θ)*a|≤3 → |θ|≤ρ → |η|≤ρ → |actionMean a-a|≤ρ → ρ≤1 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let τ := Real.sqrt (t:ℝ)
      let r := ((t+1:ℕ):ℝ)*saddleMean a θ
      let f := R41_referenceDensity a (t+1) r
      let Q := 1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r
      let b := actionMean a-a
      let v := fun x => (referencePayoff a N t x).toReal
      1≤τ*ρ → r=(t:ℝ)*saddleMean a η →
      |deriv (fun c => ∫ z,v (r-z) ∂incrementLaw c) a-
        actionP a*(f*(saddleMean a θ-(2*a-actionMean a))/2+b*Q/N)|≤actionP a*f*C*ρ^2 := by
  let Cpre := 8321*(6*R41_densityConst 0+5*(2*R41_centerConst 1+2*R41_densityConst 2)+16*R41_densityConst 2)
  let Cf := 224/halfNormalFloor
  let A₁ := 8*Real.exp (3/8)*R41_doobMomentPolyConst
  let A₂ := 8*R41_doobMomentPolyConst+3*Real.exp (3/16)
  let J := R36_signedLaplaceConst
  let D := 11+A₁+A₂+Cpre*Cf+12*J
  let C := 22+D+3*D^2+D^3
  have hPre : 0≤Cpre := by unfold Cpre R41_densityConst R41_centerConst; positivity [Real.pi_pos]
  have hCf : 0≤Cf := by unfold Cf; positivity [halfNormalFloor_pos]
  have hA₁ : 0≤A₁ := by unfold A₁; positivity [R41_doobMomentPolyConst_pos]
  have hA₂ : 0≤A₂ := by unfold A₂; positivity [R41_doobMomentPolyConst_pos]
  have hJ : 0≤J := by unfold J R36_signedLaplaceConst R41_centerConst R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hD : 1≤D := by unfold D; linarith only [hA₁,hA₂,hJ,mul_nonneg hPre hCf]
  have hD₀ := zero_le_one.trans hD
  refine ⟨C,by unfold C; positivity,?_⟩
  intro a μ θ η ρ N n ha ha3 hμ hN hn htN hθ hη hηU hθη hsc₀ hsc₁ hθρ hηρ hb hρ₁
    hCut hSkew hErr t τ r f Q b v hτρ hr
  let T := (t:ℝ)
  let T₁ := ((t+1:ℕ):ℝ)
  let p := actionP a
  let q := 1-θ
  let ν := tiltedVariance a 0+b^2
  let A := (actionMGF a η^t*weightExp (-η*r)).toReal
  let B₁ := A*R36_predecessorCurvatureSize a η N n
  let B₂ := A*R36_predecessorThirdSize a η N n
  let e := J/T₁*(1/q^2+1/q^3)
  let e₁ := |θ|/q+e
  let e₂ := θ^2/q+1/(N:ℝ)+e
  let M₁ := 8*Real.exp (a/8)*R41_doobMomentPolyConst
  let M₂ := 8*R41_doobMomentPolyConst+a*Real.exp (a/16)
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hT : 0<T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hT₁ : T≤T₁ := by unfold T T₁; exact_mod_cast (show t≤t+1 by omega)
  have hT₁p := hT.trans_le hT₁
  have hTn : T≤(N:ℝ) := by unfold T t; exact_mod_cast htN
  have hNp := hT.trans_le hTn
  have hρ : 0≤ρ := (abs_nonneg θ).trans hθρ
  have heft : n+1+16=t+1 := by unfold t; omega
  have hc₁ := hCut.trans hT₁
  have hs₁ := hSkew.trans hT₁
  have he₁ := hErr.trans (mul_le_mul_of_nonneg_left hT₁ (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hf := (R36_actual_reference_saddle_jets a μ θ N (n+1) ha hμ hN hθ hsc₁
    (by simpa only [heft] using hc₁) (by simpa only [heft] using hs₁) (by simpa only [heft] using he₁)).1
  simp only [heft] at hf
  change 0<f at hf
  have hηp : η<1 := by have e := (abs_le.mp hη).2; linarith only [e]
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hAf := R36_tube_predecessor_likelihood_next_density a θ η n ha ha3 hθ hsc₁ hθη hηp hc₁ hs₁ he₁ hr
  have ⟨hPre₁,hPre₂⟩ := R36_predecessor_reference_tube_shapes a η ρ n N hη hηρ hρ₁ htN hτρ
  have hPre₁₀ := (R36_small_reference_curvature a μ η N n ha hμ hN hn hη hηU hsc₀ hCut hSkew hErr).1
  have hPre₂₀ := (R36_small_reference_third a μ η N n ha hμ hN hn hη hηU hsc₀ hCut hSkew hErr).1
  have hB₁ : 0≤B₁ := mul_nonneg hA hPre₁₀
  have hB₂ : 0≤B₂ := mul_nonneg hA hPre₂₀
  have hDc : Cf*Cpre≤D := by
    unfold D; nlinarith only [hA₁,hA₂,hJ]
  have hB₁' : B₁≤D*f*ρ := by
    have H := mul_le_mul hAf hPre₁ hPre₁₀ (by positivity : 0≤Cf*τ*f)
    refine H.trans ((le_of_eq (by field_simp [hτ.ne'] <;> ring : (Cf*τ*f)*(Cpre*ρ/τ)=(Cf*Cpre)*f*ρ)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDc hf.le) hρ
  have hB₂' : B₂≤D*f*ρ^2 := by
    have H := mul_le_mul hAf hPre₂ hPre₂₀ (by positivity : 0≤Cf*τ*f)
    refine H.trans ((le_of_eq (by field_simp [hτ.ne'] <;> ring : (Cf*τ*f)*(Cpre*ρ^2/τ)=(Cf*Cpre)*f*ρ^2)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDc hf.le) (sq_nonneg ρ)
  have hq : 0<q := by unfold q; have e := (abs_le.mp hθ).2; linarith only [e]
  have hqi : 1/q≤2 := by
    apply (div_le_iff₀ hq).2
    unfold q
    have h := (abs_le.mp hθ).2
    linarith only [h]
  have hqj (j : ℕ) : 1/q^j≤2^j := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/q) hqi j
    rwa [div_pow,one_pow] at h
  have hqe : 1/q^2+1/q^3≤12 := by
    have h₂ := hqj 2
    have h₃ := hqj 3
    nlinarith only [h₂,h₃]
  have hρ₂ : ρ^2≤ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ]
  have hTρ : 1≤T*ρ^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    rwa [one_pow,mul_pow,Real.sq_sqrt hT.le] at H
  have hI : 1/T≤ρ^2 := (div_le_iff₀ hT).2 (by nlinarith only [hTρ])
  have hIk (m : ℝ) (hm : T ≤ m) : 1/m≤ρ^2 :=
    (div_le_div_of_nonneg_left zero_le_one hT hm).trans hI
  have hE : e≤12*J*ρ^2 := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (hIk _ hT₁) hJ) hqe (by positivity) (by positivity)
    rw [← div_eq_mul_one_div] at H
    exact H.trans_eq (by ring)
  have h₁ : 0≤e₁ := by unfold e₁ e; positivity
  have h₂ : 0≤e₂ := by unfold e₂ e; positivity
  have h₁' : e₁≤D*ρ := by
    have H := mul_le_mul hθρ hqi (by positivity : 0≤1/q) hρ
    rw [← div_eq_mul_one_div] at H
    have E := hE.trans (mul_le_mul_of_nonneg_left hρ₂ (by positivity))
    have Hd := mul_le_mul_of_nonneg_right (show 2+12*J≤D by unfold D; linarith only [hA₁,hA₂,mul_nonneg hPre hCf]) hρ
    unfold e₁
    nlinarith only [H,E,Hd]
  have h₂' : e₂≤D*ρ^2 := by
    have H := mul_le_mul (pow_le_pow_left₀ (abs_nonneg θ) hθρ 2) hqi (by positivity : 0≤1/q) (sq_nonneg ρ)
    rw [sq_abs,← div_eq_mul_one_div] at H
    have Hd := mul_le_mul_of_nonneg_right (show 3+12*J≤D by unfold D; linarith only [hA₁,hA₂,mul_nonneg hPre hCf]) (sq_nonneg ρ)
    unfold e₂
    nlinarith only [H,hE,hIk (N:ℝ) hTn,Hd]
  have hV : 0≤ν/2 := by unfold ν; positivity [tiltedVariance_pos a 0 (by norm_num)]
  have hV' : ν/2≤D := by
    have H := (R36_tube_variance_band a 0 ha' (by norm_num)).2
    have H' := pow_le_pow_left₀ (abs_nonneg b) (hb.trans hρ₁) 2
    rw [sq_abs] at H'
    unfold ν D
    nlinarith only [H,H',hA₁,hA₂,hJ,mul_nonneg hPre hCf]
  have hM₁ : 0≤M₁ := by unfold M₁; positivity [R41_doobMomentPolyConst_pos]
  have hM₂ : 0≤M₂ := by unfold M₂; positivity [R41_doobMomentPolyConst_pos]
  have hM₁' : M₁≤D := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha3] : a/8≤3/8)) (by norm_num : (0:ℝ)≤8))
      R41_doobMomentPolyConst_pos.le
    exact h.trans (by unfold D; linarith only [hA₂,hJ,mul_nonneg hPre hCf])
  have hM₂' : M₂≤D := by
    have h := mul_le_mul ha3 (Real.exp_le_exp.mpr (by linarith only [ha3] : a/16≤3/16))
      (Real.exp_nonneg _) (by norm_num : (0:ℝ)≤3)
    refine (add_le_add le_rfl h).trans ?_
    show A₂≤D
    unfold D
    linarith only [hA₁,hJ,mul_nonneg hPre hCf]
  have hB := R36_reference_error_numeric ρ b ν f B₁ B₂ M₁ M₂ e₁ e₂ θ D hρ hρ₁ hf hD hV hB₁ hB₂
    hM₁ hM₂ h₁ h₂ hb hθρ hV' hM₁' hM₂' hB₁' hB₂' h₁' h₂'
  have H := R36_matched_reference_action_lead a μ θ η N n ha ha3 hμ hN hn hθ hη hηU hsc₀ hsc₁
    hCut hSkew hErr hr
  apply H.trans
  have hi := mul_le_mul_of_nonneg_left hB (mul_nonneg (actionP_pos a).le hf.le)
  change p*f*((8*B₂*Real.exp (a/8)*R41_doobMomentPolyConst+(|b| *B₁+(ν/2)*B₂)*M₂)/f+
    |b| *e₁+(ν/2)*e₂+(43*θ^2+b^2*|θ|)/2)≤p*f*C*ρ^2
  rw [show 8*B₂*Real.exp (a/8)*R41_doobMomentPolyConst=M₁*B₂ by unfold M₁; ring]
  change p*f*((M₁*B₂+(|b| *B₁+(ν/2)*B₂)*M₂)/f+|b| *e₁+(ν/2)*e₂+(43*θ^2+b^2*|θ|)/2)≤p*f*(C*ρ^2) at hi
  exact hi.trans_eq (by ring)

#print axioms R36_physical_tube_reference_lead
end StrongMaximalEndpoint
