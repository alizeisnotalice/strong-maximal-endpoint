import StrongMaximal.ChangedActionR36ActualJensenBridge
import StrongMaximal.ChangedActionR36CorrectionLikelihood
import StrongMaximal.ChangedActionR36FarActionBound
import StrongMaximal.ChangedActionR36SignedPayoffRatio

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 2200000 in
/-- On the reachable half-line, the phase oscillation retains the reference
saddle likelihood.  The terminal survival term is charged to U rather than W. -/
theorem R36_phase_oscillation_with_likelihood (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    {N : ℕ} (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r A W E₀ E₁ B₁ : ℝ)
    (hA : 0 ≤ A) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hB₁ : 0 ≤ B₁) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    let w := R41_actualPhase a ℓ α s N t
    let L := (A/v r)*(E₁+W*B₁+E₀/(N:ℝ))
    (∀ x≤r, 0 ≤ w x ∧ w x≤W) →
    (∀ x≤r, |U x|≤E₀*A*Real.exp ((r-x)/16)) →
    (∀ x≤r, |deriv U x|≤E₁*A*Real.exp ((r-x)/16)) →
    (∀ x≤r, |deriv v x|≤B₁*A*Real.exp ((r-x)/16)+v x/(N:ℝ)) →
    0 ≤ L ∧ ∀ z≥0, |w (r-z)-w r|≤L*z*Real.exp (z/16) := by
  intro t v U w L hW hU₀ hU₁ hV₁
  have hv (x : ℝ) : 0 < v x := (R36_reference_toReal_finite a hN t x).1
  have hW₀ := (hW r le_rfl).1.trans (hW r le_rfl).2
  have hL : 0 ≤ L := by unfold L; positivity
  have hdv (x : ℝ) : DifferentiableAt ℝ v x :=
    (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x).1.differentiableAt
  have hdu (x : ℝ) : DifferentiableAt ℝ U x :=
    R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn x
  have hw (x : ℝ) : DifferentiableAt ℝ w x := (hdu x).div (hdv x) (hv x).ne'
  refine ⟨hL,?_⟩
  intro z hz
  refine (R36_weighted_first_difference_from_right w hL (show (0:ℝ)≤1/16 by norm_num)
    (fun x _ => hw x) ?_ z hz).trans_eq (by rw [show (1/16:ℝ)*z=z/16 by ring])
  intro x hx
  let X := Real.exp ((r-x)/16)
  have hX : 0 ≤ X := Real.exp_nonneg _
  have hN' : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hvM : v r≤v x := R36_reference_antitone_toReal a hN t hx
  have hwv : w x*v x=U x := by change U x/v x*v x=U x; field_simp [(hv x).ne']
  have H := ((hdu x).hasDerivAt.div (hdv x).hasDerivAt (hv x).ne').deriv
  change deriv w x=(deriv U x*v x-U x*deriv v x)/(v x)^2 at H
  have he : deriv w x=(deriv U x-w x*deriv v x)/v x := by
    rw [H]; change _=(deriv U x-(U x/v x)*deriv v x)/v x
    field_simp [(hv x).ne']
  have hU := (le_abs_self (U x)).trans (hU₀ x hx)
  have hp : w x*|deriv v x|≤(W*B₁+E₀/(N:ℝ))*A*X := by
    refine (mul_le_mul_of_nonneg_left (hV₁ x hx) (hW x hx).1).trans ?_
    change w x*(B₁*A*X+v x/(N:ℝ))≤_
    rw [mul_add,show w x*(v x/(N:ℝ))=U x/(N:ℝ) by rw [← mul_div_assoc,hwv]]
    exact (add_le_add (mul_le_mul_of_nonneg_right (hW x hx).2 (by positivity))
      (div_le_div_of_nonneg_right hU hN')).trans_eq (by ring)
  rw [he,abs_div,abs_of_pos (hv x)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (hv x).le).trans ?_
  rw [abs_mul,abs_of_nonneg (hW x hx).1]
  let J := (E₁+W*B₁+E₀/(N:ℝ))*A*X
  have hJ : 0 ≤ J := by unfold J; positivity
  calc
    (|deriv U x|+w x*|deriv v x|)/v x ≤ J/v x :=
      div_le_div_of_nonneg_right ((add_le_add (hU₁ x hx) hp).trans_eq (by unfold J X; ring)) (hv x).le
    _ ≤ J/v r := div_le_div_of_nonneg_left hJ (hv r) hvM
    _ = L*Real.exp ((1/16)*(r-x)) := by
      unfold J L X
      rw [show (1/16:ℝ)*(r-x)=(r-x)/16 by ring]
      ring

set_option maxHeartbeats 2000000 in
/-- The Jensen remainder, normalized by the adjacent physical density, has
the scale τ⁴ρ⁷.  Retaining both likelihood ratios is essential on the left. -/
theorem R36_likelihood_jensen_numeric (A v v₁ f L C M W τ ρ : ℝ)
    (hA : 0 ≤ A) (hv : 0 < v) (hv₁ : 0 ≤ v₁) (hf : 0 ≤ f)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hAv : A/v ≤ C*τ*ρ) (hAf : A ≤ C*τ*f)
    (hv₁v : v₁ ≤ C*v) (hLe : L ≤ C*τ*ρ^3) :
    v₁*(Real.exp W/2*((A/v)*L)^2*M) ≤
      (Real.exp W/2*M*C^5)*f*τ^4*ρ^7 := by
  have hb : 0 ≤ Real.exp W/2*M := by positivity
  have hAv₀ : 0 ≤ A/v := div_nonneg hA hv.le
  have hLe₀ : 0 ≤ C*τ*ρ^3 := by positivity
  have hh : v₁*(A/v) ≤ C*A := by
    refine (mul_le_mul_of_nonneg_right hv₁v hAv₀).trans_eq ?_
    field_simp [hv.ne']
  have hh' : v₁*(A/v) ≤ C*(C*τ*f) :=
    hh.trans (mul_le_mul_of_nonneg_left hAf hC)
  have hsq := pow_le_pow_left₀ hL hLe (2:ℕ)
  have h₁ := mul_le_mul hh' hAv hAv₀ (by positivity : 0≤C*(C*τ*f))
  have h₂ := mul_le_mul h₁ hsq (sq_nonneg _) (by positivity :
    0 ≤ (C*(C*τ*f))*(C*τ*ρ))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb
  convert h₃ using 1 <;> ring

set_option maxHeartbeats 2200000 in
/-- Actual Jensen step with the likelihood-preserving phase estimate plugged in. -/
theorem R36_actual_reference_jensen_with_likelihood (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    {N : ℕ} (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3)
    (hμ : μ=1+Real.exp (-μ)) (hα : 0 ≤ α)
    (n : ℕ) (hn : 0<n) (r A W E₀ E₁ B₁ M : ℝ)
    (hA : 0 ≤ A) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hB₁ : 0 ≤ B₁) :
    let t := n+16
    let ν := R41_payoffDoob a a N t r
    let v := fun x => (referencePayoff a N t x).toReal
    let v₁ := (referencePayoff a N (t+1) r).toReal
    let U := R41_poissonPotential a ℓ α s t
    let w := R41_actualPhase a ℓ α s N t
    let L := (A/v r)*(E₁+W*B₁+E₀/(N:ℝ))
    0 ≤ s t → s t ≤ s (t+1) →
    (∀ x≤r, 0 ≤ w x ∧ w x≤W) →
    (∀ x≤r, |U x|≤E₀*A*Real.exp ((r-x)/16)) →
    (∀ x≤r, |deriv U x|≤E₁*A*Real.exp ((r-x)/16)) →
    (∀ x≤r, |deriv v x|≤B₁*A*Real.exp ((r-x)/16)+v x/(N:ℝ)) →
    Integrable (fun z => z^2*Real.exp (z/8)) ν →
    (∫ z,z^2*Real.exp (z/8) ∂ν)≤M →
    (∫ z,R36_correctedReal a ℓ α s N t (r-z) ∂incrementLaw a)+
      R41_poissonSource a ℓ α s t r ≤
      R36_correctedReal a ℓ α s N (t+1) r+v₁*(Real.exp W/2*L^2*M) := by
  intro t ν v v₁ U w L hs hmono hW hu hu' hv' hI hM
  obtain ⟨hL,hOsc⟩ := R36_phase_oscillation_with_likelihood a μ ℓ α s hN ha ha' hμ
    n hn r A W E₀ E₁ B₁ hA hE₀ hE₁ hB₁ hW hu hu' hv'
  have he (z : ℝ) : (2:ℝ)*(1/16)*z=z/8 := by ring
  exact R36_reference_Jensen_source_bridge a μ ℓ α s ha hμ hα hN (t:=t)
    (by unfold t; omega) hs hmono r W L (1/16) M hL hW
    (fun z hz => by simpa only [show (1/16:ℝ)*z=z/16 by ring] using hOsc z hz)
    (by simpa only [he] using hI) (by simpa only [he] using hM)

set_option maxHeartbeats 1800000 in
/-- At a physical saddle the next reference payoff is bounded by the current
one, uniformly even when both payoffs are small. -/
theorem R36_adjacent_payoff_from_signed_saddle (a μ θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (htN : p+3≤N) (ha : 0 ≤ a) (ha' : |a|≤3)
    (hμ : μ=1+Real.exp (-μ)) (hθ : θ≤1/32)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let v := fun x => (referencePayoff a N t x).toReal
    (referencePayoff a N (t+1) r).toReal≤8*R36_signedRatioConst*v r := by
  intro t r v
  have hv : 0 ≤ v r := ENNReal.toReal_nonneg
  let C := R36_signedRatioConst*v r
  have hC : 0 ≤ C := mul_nonneg R36_signedRatioConst_nonneg hv
  have hm : Measurable (fun z => v (r-z)) :=
    ((measurable_referencePayoff a N t).comp (by fun_prop)).ennreal_toReal
  have h := tiltedIncrement_expGrowth_integral_abs_le a 0 C ha le_rfl (by norm_num) hC
    (fun z => v (r-z)) hm (fun z hz => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (R36_signed_payoff_ratio a μ θ hN hp htN ha ha' hμ hθ hCut hSkew hErr z hz).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hz])) hC))
  rw [R41_tiltedIncrement_zero] at h
  rw [R36_reference_toReal_step a μ ha hμ hN]
  exact (le_abs_self _).trans (h.trans_eq (by unfold C; ring))

#print axioms R36_phase_oscillation_with_likelihood
#print axioms R36_likelihood_jensen_numeric
#print axioms R36_actual_reference_jensen_with_likelihood
#print axioms R36_adjacent_payoff_from_signed_saddle
end StrongMaximalEndpoint
