import StrongMaximal.ChangedActionR36CorrectionSecondActual
import StrongMaximal.ChangedActionR36PotentialLikelihoodValue
import StrongMaximal.ChangedActionR36PotentialLikelihood
import StrongMaximal.ChangedActionR36PotentialLikelihoodSecond
import StrongMaximal.ChangedActionR36ReferenceLikelihoodFirst
import StrongMaximal.ChangedActionR36ReferenceLikelihoodSecond

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2400000 in
/-- Cancellation must retain the actual saddle likelihood even on the left.
The 1/N term multiplies the actual U, not a uniform phase envelope. -/
theorem R36_correction_jets_with_likelihood (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r z A W E₀ E₁ E₂ B₁ B₂ : ℝ) (hz : 0≤z)
    (hA : 0 ≤ A) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    let F := R36_nonlinearCorrection a ℓ α s N t
    let w := fun x => U x/v x
    let x := r-z
    let X := Real.exp (z/16)
    let L := E₁+W*B₁+E₀/(N:ℝ)
    (0 ≤ w x ∧ w x≤W) →
    |U x|≤E₀*A*X →
    |deriv U x|≤E₁*A*X →
    |deriv (deriv U) x|≤E₂*A*X →
    |deriv v x|≤B₁*A*X+v x/(N:ℝ) →
    |deriv (deriv v) x|≤B₂*A*X →
    |deriv F x|≤Real.exp W*(W^2*B₁+W*E₀/(N:ℝ)+E₁)*A*Real.exp (z/8) ∧
    HasDerivAt (deriv F) (deriv (deriv F) x) x ∧
    |deriv (deriv F) x|≤Real.exp W*(W^2*B₂+E₂+(A/v r)*L^2)*A*Real.exp (z/8) := by
  intro t v U F w x X L hW hU₀ hU₁ hU₂ hV₁ hV₂
  have hW₀ : 0 ≤ W := hW.1.trans hW.2
  have hv : 0 < v x := (R36_reference_toReal_finite a hN t x).1
  have hvR : 0 < v r := (R36_reference_toReal_finite a hN t r).1
  have hvM : v r≤v x := R36_reference_antitone_toReal a hN t (sub_le_self _ hz)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL : 0 ≤ L := by unfold L; positivity
  have hX : 0 < X := Real.exp_pos _
  have hX2 : X^2=Real.exp (z/8) := by
    unfold X
    rw [pow_two,← Real.exp_add,show z/16+z/16=z/8 by ring]
  have hX' : X≤Real.exp (z/8) := Real.exp_le_exp.mpr (by linarith only [hz])
  have hwv : w x*v x=U x := by unfold w; field_simp [hv.ne']
  have hU0' : 0 ≤ U x := hwv ▸ mul_nonneg hW.1 hv.le
  rw [abs_of_nonneg hU0'] at hU₀
  have hu : DifferentiableAt ℝ U x :=
    R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn x
  have hV : DifferentiableAt ℝ v x :=
    (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x).1.differentiableAt
  have hwd := (hu.hasDerivAt.div hV.hasDerivAt hv.ne').deriv
  change deriv w x=(deriv U x*v x-U x*deriv v x)/(v x)^2 at hwd
  have e : deriv w x=(deriv U x-w x*deriv v x)/v x := by
    rw [hwd]
    unfold w
    field_simp [hv.ne']
  have hyp : w x*|deriv v x|≤(W*B₁+E₀/(N:ℝ))*A*X := by
    refine (mul_le_mul_of_nonneg_left hV₁ hW.1).trans ?_
    rw [mul_add,show w x*(v x/(N:ℝ))=U x/(N:ℝ) by rw [← mul_div_assoc,hwv]]
    have H₁ := mul_le_mul_of_nonneg_right hW.2 (show 0≤B₁*A*X by positivity)
    have H₂ := div_le_div_of_nonneg_right hU₀ hn'.le
    exact (add_le_add H₁ H₂).trans_eq (by ring)
  have hw' : |deriv w x|≤(L*A*X)/v x := by
    rw [e,abs_div,abs_of_pos hv]
    apply div_le_div_of_nonneg_right _ hv.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hW.1]
    exact (add_le_add hU₁ hyp).trans_eq (by unfold L; ring)
  have hF₁ := (R36_actual_correction_jet_budget a μ ℓ α s hN ha ha' hμ n hn x W hW.1 hW.2).1
  obtain ⟨hF₂,hbf⟩ := R36_actual_correction_second_budget a μ ℓ α s hN ha ha' hμ n hn x W hW.1 hW.2
  have hp : Real.exp (w x)≤Real.exp W := Real.exp_le_exp.mpr hW.2
  -- Use the pointwise square coefficient before replacing one w-factor by W.
  have hdv (y : ℝ) : HasDerivAt v (deriv v y) y :=
    (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) y).1.differentiableAt.hasDerivAt
  have hf : F=(fun y => R36_exponentiated v U y-v y) := rfl
  have hf' := R36_correction_jet_first v U x _ _ hv.ne' (hdv x) hu.hasDerivAt
  have hsmall : |Real.exp (w x)*(1-w x)-1|≤Real.exp W*W*w x := by
    refine (R36_exp_cancellation_coefficient hW.1).trans ?_
    have hh := mul_le_mul_of_nonneg_right hW.2 hW.1
    have H := mul_le_mul hp hh (mul_nonneg hW.1 hW.1) (Real.exp_nonneg _)
    exact (by simpa only [pow_two,mul_assoc] using H)
  have hF : |deriv F x|≤Real.exp W*(W^2*B₁+W*E₀/(N:ℝ)+E₁)*A*X := by
    rw [hf,hf'.deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (Real.exp (w x)),abs_of_nonneg (Real.exp_nonneg _)]
    have e₁ := mul_le_mul hsmall (le_refl (|deriv v x|)) (abs_nonneg _) (by positivity)
    have e₂ := mul_le_mul hp hU₁ (abs_nonneg _) (Real.exp_nonneg _)
    have e₃ := mul_le_mul_of_nonneg_left hyp (show 0≤Real.exp W*W by positivity)
    have H₁ : (Real.exp W*W*w x)*|deriv v x|≤Real.exp W*W*((W*B₁+E₀/(N:ℝ))*A*X) := by
      rw [mul_assoc]
      exact e₃
    exact (add_le_add (e₁.trans H₁) e₂).trans_eq (by ring)
  have hvwx : v x*(deriv w x)^2≤A*((A/v r)*L^2)*Real.exp (z/8) := by
    have hNle : 0≤(L*A*X) := by positivity
    have H := (pow_le_pow_left₀ (abs_nonneg (deriv w x)) hw' (2:ℕ))
    rw [sq_abs] at H
    have h₁ := mul_le_mul_of_nonneg_left H hv.le
    have he : v x*((L*A*X)/v x)^2=(L*A*X)^2/v x := by field_simp [hv.ne'] <;> ring
    rw [he] at h₁
    have h₂ := div_le_div_of_nonneg_left (sq_nonneg (L*A*X)) hvR hvM
    exact (h₁.trans h₂).trans_eq (by rw [mul_pow,mul_pow,hX2]; ring)
  have hv₂ := hV₂.trans (mul_le_mul_of_nonneg_left hX' (mul_nonneg hB₂ hA))
  have hu₂ := hU₂.trans (mul_le_mul_of_nonneg_left hX' (mul_nonneg hE₂ hA))
  refine ⟨hF.trans (mul_le_mul_of_nonneg_left hX' (by positivity)),
    hF₂.hasDerivAt,hbf.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv₂ (sq_nonneg _)) hu₂) hvwx)
      (Real.exp_nonneg _)).trans_eq (by ring)

#print axioms R36_correction_jets_with_likelihood
end StrongMaximalEndpoint
