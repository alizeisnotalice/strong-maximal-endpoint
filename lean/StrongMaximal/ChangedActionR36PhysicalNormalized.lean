import StrongMaximal.ChangedActionR36TubeNormalized
import StrongMaximal.ChangedActionR36ClockIndependentPhase
import StrongMaximal.ChangedActionR36DoobEnclosure

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 14000000 in
/-- Actual normalized Jensen loss and nonlinear change-of-action slope in
the signed predecessor/successor tube. No spatial jet hypotheses remain. -/
theorem R36_physical_tube_normalized (α K : ℝ) (hα : 0≤α) (hK : 0≤K) :
    ∃ CJ CA CF : ℝ, 0≤CJ ∧ 0≤CA ∧ 0≤CF ∧
    ∀ (a μ θ η ζ ℓ ρ : ℝ) (s : ℕ→ℝ) (n N : ℕ),
      0<N → 16≤n → n+16≤N → 0≤a → a≤3 → μ=1+Real.exp (-μ) →
      |θ|≤1/12 → |η|≤1/32 → θ≤η → |(1-θ)*a|≤3 → |(1-η)*a|≤3 →
      |η|≤ρ → |actionMean a-a|≤ρ → |saddleMean a η-ℓ|≤ρ →
      0<ζ → ζ≤ρ → 2*ζ<1/12 → |saddleMean a 0-ℓ|≤K*ζ →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*ζ^2 → 5≤((n+16:ℕ):ℝ)*ζ →
      0 ≤ s (n+16) → s (n+16) ≤ Real.log ((n+16:ℕ):ℝ) → s (n+16) ≤ s (n+17) →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      (96*R41_payoffConst*changedActionMomentConst)^2≤2*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let r := ((t+1:ℕ):ℝ)*saddleMean a θ
      let f := R41_referenceDensity a (t+1) r
      let V := R36_correctedReal a ℓ α s N
      let F := R36_nonlinearCorrection a ℓ α s N t
      1≤τ*ρ → τ^2*ρ^3≤1 → r≤((t+1:ℕ):ℝ)*saddleMean a ζ →
      r=T*saddleMean a η →
      ((∫ z,V t (r-z) ∂incrementLaw a)+R41_poissonSource a ℓ α s t r≤
        V (t+1) r+CJ*f*τ^4*ρ^7) ∧
      |deriv (fun c => ∫ z,F (r-z) ∂incrementLaw c) a|≤
        actionP a*CA*f*(τ^2*ρ^4+τ^4*ρ^6) ∧
      (∀ z≥0, |deriv F (r-z)|≤CF*f*τ^2*ρ^3*Real.exp (z/8)) := by
  obtain ⟨Cp,hCp,hJ⟩ := R36_actual_uniform_tube_potential_jets α hα
  obtain ⟨Cw,hCw,hW⟩ := R36_phase_global_clock_gate α K hα hK
  let Cb := 3*R41_densityConst 0
  let Cv := 6/R41_zeroTiltFloorConst
  let Cf := 224/halfNormalFloor
  let Cy := 8*R36_signedRatioConst
  let C := Cp+Cw+Cb+Cv+Cf+Cy
  let M := R36_positiveMomentConst
  let D := C+(C+C^2+C^3)+(C+C^3+C*(2*C+C^2)^2)
  let k := 8*R41_doobMomentPolyConst
  have hCb : 0≤Cb := by unfold Cb R41_densityConst; positivity [Real.pi_pos]
  have hCv : 0≤Cv := by unfold Cv; positivity [R41_zeroTiltFloorConst_pos]
  have hCf : 0≤Cf := by unfold Cf; positivity [halfNormalFloor_pos]
  have hCy : 0≤Cy := by unfold Cy; positivity [R36_signedRatioConst_nonneg]
  have hC : 0≤C := by unfold C; positivity
  have hD : 0≤D := by unfold D; positivity
  have hk : 0≤k := by unfold k; positivity [R41_doobMomentPolyConst_pos]
  have hM : 0≤M := (by positivity [R41_doobMomentPolyConst_pos,R36_middleTiltFloor_pos] :
    0≤32*R41_doobMomentPolyConst/(Real.exp (-5)*R36_middleTiltFloor)).trans (le_max_left _ _)
  refine ⟨Real.exp D/2*M*D^5,Real.exp (3/8)*(Real.exp D*D*C*(1+k)),Real.exp D*D*C,by positivity,by positivity,by positivity,?_⟩
  intro a μ θ η ζ ℓ ρ s n N hN hn htN ha ha3 hμ hθ hη hθη hsc₁ hsc₀ hηρ hb hdisp
    hζ hζρ hζs hdisp₀ hlog hlarge hs hslog hss hCut hSkew hErr hBig t T τ r f V F hτρ hsmall hr₁ hr
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hρ : 0≤ρ := hζ.le.trans hζρ
  have hT : 0≤T := Nat.cast_nonneg _
  have hτ : 0≤τ := Real.sqrt_nonneg _
  have ht : n+13+3=t := by unfold t; omega
  have ht' : n+13+4=t+1 := by unfold t; omega
  have hη' := hη.trans (by norm_num : (1/32:ℝ)≤1/12)
  have hη₁ : η<1 := by have e := (abs_le.mp hη').2; linarith only [e]
  let A := (actionMGF a η^t*weightExp (-η*r)).toReal
  let W := Cw*T*ζ^3
  let v := fun x => (referencePayoff a N t x).toReal
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hf : 0≤f := (R41_referenceDensity_bounds ha (t+1) r).1
  have hv : 0≤v r := ENNReal.toReal_nonneg
  have hlogζ : Real.log T≤T*ζ^2 := by linarith only [hlog]
  have hlogρ : Real.log T≤T*ρ^2 := hlogζ.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ.le hζρ 2) hT)
  have hW₀ : 0≤W := by unfold W; positivity
  have hW' : W≤C*τ^2*ρ^3 := by
    unfold τ
    rw [Real.sq_sqrt hT]
    have hw : Cw≤C := by unfold C; linarith only [hCp,hCb,hCv,hCf,hCy]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw hT) (pow_le_pow_left₀ hζ.le hζρ 3)
      (pow_nonneg hζ.le 3) (by positivity)
  have hW'' (x : ℝ) (hx : x≤r) :
      0 ≤ R41_actualPhase a ℓ α s N t x ∧ R41_actualPhase a ℓ α s N t x≤W :=
    hW a ℓ ζ x s N n hN ha ha3 hζ hζs (by omega) hs (hslog.trans hlogζ)
      hCut hSkew hErr (hx.trans hr₁) hdisp₀ hlog hlarge
  have hU := hJ a η ℓ α ρ s n N hN hn ha ha' hsc₀ hη hηρ hα le_rfl
    (by simpa only [abs_of_nonneg hs] using hslog.trans hlogρ) hdisp hτρ hlogρ hCut hSkew hErr
  have hU' (z : ℝ) (hz : 0≤z) :
      let U := R41_poissonPotential a ℓ α s t
      |U (r-z)|≤(C*τ*ρ^2)*A*Real.exp (z/16) ∧
      |deriv U (r-z)|≤(C*τ*ρ^3)*A*Real.exp (z/16) ∧
      |deriv (deriv U) (r-z)|≤(C*τ*ρ^4)*A*Real.exp (z/16) := by
    have h := hU z hz
    rw [← hr] at h
    have hcp : Cp≤C := by unfold C; linarith only [hCw,hCb,hCv,hCf,hCy]
    have hB (j : ℕ) : (Cp*τ*ρ^j)*A*Real.exp (z/16)≤(C*τ*ρ^j)*A*Real.exp (z/16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcp hτ) (pow_nonneg hρ j)) hA) (Real.exp_nonneg _)
    exact ⟨h.1.trans (hB 2),h.2.1.trans (hB 3),h.2.2.trans (hB 4)⟩
  have hV := (R36_actual_uniform_tube_payoff_jets a μ η hN ha ha' hμ n hη hsc₀ hCut hSkew hErr).2
  have hV' (z : ℝ) (hz : 0≤z) :
      |deriv v (r-z)|≤(C/τ)*A*Real.exp (z/16)+v (r-z)/(N:ℝ) ∧
      |deriv (deriv v) (r-z)|≤(C/τ)*A*Real.exp (z/16) := by
    have h := hV z hz
    rw [← hr] at h
    have hcb : Cb≤C := by unfold C; linarith only [hCp,hCw,hCv,hCf,hCy]
    have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcb hτ) hA) (Real.exp_nonneg (z/16))
    exact ⟨h.1.trans (add_le_add hb' le_rfl),h.2.trans hb'⟩
  have hAv := R36_tube_actual_likelihood_payoff a η ρ hN (p:=n+13) (by omega) ha' hη' hηρ
    (by simpa only [ht] using hτρ) (by simpa only [ht] using hCut)
    (by simpa only [ht] using hSkew) (by simpa only [ht] using hErr)
  simp only [ht] at hAv
  change (actionMGF a η^t*weightExp (-η*(T*saddleMean a η))).toReal/
    v (T*saddleMean a η)≤Cv*τ*ρ at hAv
  rw [← hr] at hAv
  have hAv' : A/v r≤C*τ*ρ := hAv.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show Cv≤C by unfold C; linarith only [hCp,hCw,hCb,hCf,hCy]) hτ) hρ)
  have hinc : T≤((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t≤t+1 by omega)
  have hAf := R36_tube_predecessor_likelihood_next_density a θ η n ha ha3 hθ hsc₁ hθη hη₁
    (hCut.trans hinc) (hSkew.trans hinc)
    (hErr.trans (mul_le_mul_of_nonneg_left hinc (by positivity [Real.pi_pos,halfNormalFloor_pos]))) hr
  have hAf' : A≤C*τ*f := hAf.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show Cf≤C by unfold C; linarith only [hCp,hCw,hCb,hCv,hCy]) hτ) hf)
  have hy := R36_adjacent_payoff_from_signed_saddle a μ η hN (p:=n+13) (by omega)
    (by simpa only [ht] using htN) ha ha' hμ ((le_abs_self η).trans hη)
    (by simpa only [ht] using hCut) (by simpa only [ht] using hSkew) (by simpa only [ht] using hErr)
  simp only [ht] at hy
  change (referencePayoff a N (t+1) (T*saddleMean a η)).toReal≤Cy*v (T*saddleMean a η) at hy
  rw [← hr] at hy
  have hy' : (referencePayoff a N (t+1) r).toReal≤C*v r := hy.trans
    (mul_le_mul_of_nonneg_right (show Cy≤C by unfold C; linarith only [hCp,hCw,hCb,hCv,hCf]) hv)
  have hr₀ : 0≤r := by rw [hr]; positivity [R41_saddleMean_positive a η ha hη₁]
  have hm := R36_doob_moment_upper_enclosure a μ a ζ r hN (p:=n+13) (by omega)
    (by simpa only [ht] using htN) ha ha3 hμ ha hζ.le (by linarith only [hζs])
    (by simpa only [ht] using hCut) (by simpa only [ht] using hSkew) (by simpa only [ht] using hErr)
    (by simpa only [ht] using hBig) hr₀ (by simpa only [ht'] using hr₁)
  have he (z : ℝ) : (2:ℝ)*(1/16)*z=z/8 := by ring
  simp only [ht,he] at hm
  exact R36_actual_normalized_tube_budgets a μ ℓ α ρ W A f C M r s n N hN (by omega)
    ha ha3 hμ hα hρ hA hf hC hM hτρ hsmall htN hb hW' hAv' hAf' hy' hs hss
    hW'' hU' hV' hm.1 hm.2

#print axioms R36_physical_tube_normalized
end StrongMaximalEndpoint
