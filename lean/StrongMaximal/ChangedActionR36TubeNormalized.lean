import StrongMaximal.ChangedActionR36TubePayoffJets
import StrongMaximal.ChangedActionR36ActionScale
import StrongMaximal.ChangedActionR36CorrectionActionBudgets

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 4000000 in
/-- Calibrated all-line phase and spatial estimates imply the normalized
actual Jensen and reference-action perturbation bounds, without dropping
the finite-terminal term or replacing the signed likelihood by a constant. -/
theorem R36_actual_normalized_tube_budgets (a μ ℓ α ρ W A f C M r : ℝ) (s : ℕ→ℝ)
    (n N : ℕ) (hN : 0<N) (hn : 0<n) (ha : 0≤a) (ha3 : a≤3)
    (hμ : μ=1+Real.exp (-μ)) (hα : 0≤α) (hρ : 0≤ρ)
    (hA : 0≤A) (hf : 0≤f) (hC : 0≤C) (hM : 0≤M) :
    let t := n+16
    let τ := Real.sqrt (t:ℝ)
    let v := fun x => (referencePayoff a N t x).toReal
    let v₁ := (referencePayoff a N (t+1) r).toReal
    let U := R41_poissonPotential a ℓ α s t
    let w := R41_actualPhase a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N
    let F := R36_nonlinearCorrection a ℓ α s N t
    let ν := R41_payoffDoob a a N t r
    let P := C+C^2+C^3
    let Q := C+C^3+C*(2*C+C^2)^2
    let D := C+P+Q
    let k := 8*R41_doobMomentPolyConst
    1≤τ*ρ → τ^2*ρ^3≤1 → t≤N → |actionMean a-a|≤ρ →
    W≤C*τ^2*ρ^3 → A/v r≤C*τ*ρ → A≤C*τ*f → v₁≤C*v r →
    0 ≤ s t → s t ≤ s (t+1) →
    (∀ x≤r, 0≤w x ∧ w x≤W) →
    (∀ z≥0, |U (r-z)|≤(C*τ*ρ^2)*A*Real.exp (z/16) ∧
      |deriv U (r-z)|≤(C*τ*ρ^3)*A*Real.exp (z/16) ∧
      |deriv (deriv U) (r-z)|≤(C*τ*ρ^4)*A*Real.exp (z/16)) →
    (∀ z≥0, |deriv v (r-z)|≤(C/τ)*A*Real.exp (z/16)+v (r-z)/(N:ℝ) ∧
      |deriv (deriv v) (r-z)|≤(C/τ)*A*Real.exp (z/16)) →
    Integrable (fun z => z^2*Real.exp (z/8)) ν →
    (∫ z,z^2*Real.exp (z/8) ∂ν)≤M →
    ((∫ z,V t (r-z) ∂incrementLaw a)+R41_poissonSource a ℓ α s t r≤
      V (t+1) r+(Real.exp D/2*M*D^5)*f*τ^4*ρ^7) ∧
    |deriv (fun c => ∫ z,F (r-z) ∂incrementLaw c) a|≤
      actionP a*(Real.exp (3/8)*(Real.exp D*D*C*(1+k)))*f*(τ^2*ρ^4+τ^4*ρ^6) ∧
    (∀ z≥0, |deriv F (r-z)|≤(Real.exp D*D*C)*f*τ^2*ρ^3*Real.exp (z/8)) := by
  intro t τ v v₁ U w V F ν P Q D k hτρ hsmall htN hb hW hAv hAf hv₁v hs hs' hw hu hv hI hM'
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold t; positivity)
  have hτN : τ^2≤(N:ℝ) := by unfold τ; rw [Real.sq_sqrt (by positivity)]; exact_mod_cast htN
  have hv₀ := (R36_reference_toReal_finite a hN t r).1
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hr := div_nonneg hA hv₀.le
  have hw₀ := (hw r le_rfl).1.trans (hw r le_rfl).2
  have hP : 0≤P := by unfold P; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hD : 0≤D := by unfold D; positivity
  have hC' : C≤D := by unfold D; linarith only [hP,hQ]
  have hk : 0≤k := by unfold k; positivity [R41_doobMomentPolyConst_pos]
  let E₀ := C*τ*ρ^2
  let E₁ := C*τ*ρ^3
  let E₂ := C*τ*ρ^4
  let B := C/τ
  let L := E₁+W*B+E₀/(N:ℝ)
  let R := W^2*B+W*E₀/(N:ℝ)+E₁
  let S := W^2*B+E₂+(A/v r)*L^2
  have h₀ : 0≤E₀ := by unfold E₀; positivity
  have h₁ : 0≤E₁ := by unfold E₁; positivity
  have h₂ : 0≤E₂ := by unfold E₂; positivity
  have hB : 0≤B := by unfold B; positivity
  have hL₀ : 0≤L := by unfold L; positivity
  have hR₀ : 0≤R := by unfold R; positivity
  have hS₀ : 0≤S := by unfold S; positivity
  obtain ⟨hL,hR,hS⟩ := R36_nonlinear_likelihood_numeric E₀ E₁ E₂ B B W (A/v r) N C τ ρ
    h₀ h₁ h₂ hB hB hw₀ hr hC hτ hρ hτN hτρ hsmall le_rfl le_rfl le_rfl le_rfl le_rfl hW hAv
  have hL' : L≤D*τ*ρ^3 := by
    refine hL.trans ?_
    have e : 2*C+C^2≤D := by unfold D P; nlinarith only [hQ,show 0≤C^3 by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hτ.le) (pow_nonneg hρ 3)
  have hR' : R≤D*τ*ρ^3 := hR.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show P≤D by unfold D; linarith only [hC,hQ]) hτ.le) (pow_nonneg hρ 3))
  have hS' : S≤D*τ^3*ρ^6 := hS.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show Q≤D by unfold D; linarith only [hC,hP]) (pow_nonneg hτ.le 3)) (pow_nonneg hρ 6))
  have hWD : W≤D := (hW.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsmall hC])).trans hC'
  have hU₀ (x : ℝ) (hx : x≤r) : |U x|≤E₀*A*Real.exp ((r-x)/16) := by
    have H := (hu (r-x) (sub_nonneg.mpr hx)).1
    rwa [sub_sub_cancel] at H
  have hU₁ (x : ℝ) (hx : x≤r) : |deriv U x|≤E₁*A*Real.exp ((r-x)/16) := by
    have H := (hu (r-x) (sub_nonneg.mpr hx)).2.1
    rwa [sub_sub_cancel] at H
  have hV₁ (x : ℝ) (hx : x≤r) : |deriv v x|≤B*A*Real.exp ((r-x)/16)+v x/(N:ℝ) := by
    have H := (hv (r-x) (sub_nonneg.mpr hx)).1
    rwa [sub_sub_cancel] at H
  have hj := R36_actual_reference_jensen_with_likelihood a μ ℓ α s hN ha ha' hμ hα
    n hn r A W E₀ E₁ B M hA h₀ h₁ hB hs hs' hw hU₀ hU₁ hV₁ hI hM'
  have hj' := R36_likelihood_jensen_numeric A (v r) v₁ f L D M D τ ρ
    hA hv₀ ENNReal.toReal_nonneg hf hL₀ hD hM hτ.le hρ
    (hAv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hτ.le) hρ))
    (hAf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hτ.le) hf))
    (hv₁v.trans (mul_le_mul_of_nonneg_right hC' hv₀.le)) hL'
  have hj'' : v₁*(Real.exp W/2*((A/v r)*L)^2*M)≤v₁*(Real.exp D/2*((A/v r)*L)^2*M) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hWD) (by norm_num))
        (sq_nonneg _)) hM) ENNReal.toReal_nonneg
  refine ⟨hj.trans (add_le_add le_rfl (hj''.trans hj')),?_,?_⟩
  · have hAct := R36_actual_nonlinear_action_first_budget a μ ℓ α s hN ha ha3 hμ n hn r A W E₀ E₁ E₂ B B
      hA h₀ h₁ h₂ hB hB hw (fun z hz => (hu z hz).1) (fun z hz => (hu z hz).2.1)
      (fun z hz => (hu z hz).2.2) (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)
    have hScale := R36_nonlinear_action_scale A f τ ρ (actionMean a-a) W D C R S k
      hA hf hτ.le hρ hD hC hR₀ hS₀ hk hWD hb hAf hR' hS'
    have hExp : Real.exp (a/8)≤Real.exp (3/8) := Real.exp_le_exp.mpr (by linarith only [ha3])
    have hPₐ := (actionP_pos a).le
    refine hAct.trans ?_
    have H := mul_le_mul_of_nonneg_left (mul_le_mul hExp hScale (by positivity) (Real.exp_nonneg _)) hPₐ
    convert H using 1 <;> ring
  · intro z hz
    have H := (R36_correction_jets_with_likelihood a μ ℓ α s hN ha ha' hμ n hn r z A W E₀ E₁ E₂ B B hz
      hA h₀ h₁ h₂ hB hB (hw _ (sub_le_self _ hz)) (hu z hz).1 (hu z hz).2.1
      (hu z hz).2.2 (hv z hz).1 (hv z hz).2).1
    have h := mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hWD) hR' hR₀ (Real.exp_nonneg _)) hAf hA (by positivity)
    exact H.trans ((mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq (by ring))

#print axioms R36_actual_normalized_tube_budgets
end StrongMaximalEndpoint
