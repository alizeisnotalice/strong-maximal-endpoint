import StrongMaximal.ChangedActionTiltCharacteristic

namespace StrongMaximalEndpoint
open Complex
open scoped ENNReal

noncomputable def R41_gaussianRaw (ν u : ℝ) : ℝ := Real.exp (-ν*u^2/2)
noncomputable def R41_gaussianRawD1 (ν u : ℝ) : ℝ := -ν*u*R41_gaussianRaw ν u
noncomputable def R41_gaussianRawD2 (ν u : ℝ) : ℝ := (ν^2*u^2-ν)*R41_gaussianRaw ν u

theorem R41_gaussianRaw_hasDerivAt (ν u : ℝ) :
    HasDerivAt (R41_gaussianRaw ν) (R41_gaussianRawD1 ν u) u := by
  have h := (((hasDerivAt_id u).pow 2).const_mul (-ν/2)).exp
  convert h using 1
  · funext x
    unfold R41_gaussianRaw
    congr 1
    simp only [Pi.pow_apply,id_eq]
    ring
  · unfold R41_gaussianRawD1 R41_gaussianRaw
    simp only [Pi.pow_apply,id_eq,Nat.reduceSub, Nat.cast_ofNat,pow_one]
    rw [show -ν/2*u^2 = -ν*u^2/2 by ring]
    ring

theorem R41_gaussianRawD1_hasDerivAt (ν u : ℝ) :
    HasDerivAt (R41_gaussianRawD1 ν) (R41_gaussianRawD2 ν u) u := by
  have h := ((hasDerivAt_id u).const_mul (-ν)).mul (R41_gaussianRaw_hasDerivAt ν u)
  convert h using 1
  · rfl
  · unfold R41_gaussianRawD1 R41_gaussianRawD2
    simp only [id_eq]
    ring

noncomputable def R41_gaussianFactor (a θ u : ℝ) : ℂ :=
  (R41_gaussianRaw (tiltedVariance a θ) u:ℂ)

noncomputable def R41_gaussianFactorD1 (a θ u : ℝ) : ℂ :=
  (R41_gaussianRawD1 (tiltedVariance a θ) u:ℂ)

noncomputable def R41_gaussianFactorD2 (a θ u : ℝ) : ℂ :=
  (R41_gaussianRawD2 (tiltedVariance a θ) u:ℂ)

theorem R41_gaussianFactor_hasDerivAt (a θ u : ℝ) :
    HasDerivAt (R41_gaussianFactor a θ) (R41_gaussianFactorD1 a θ u) u :=
  (R41_gaussianRaw_hasDerivAt (tiltedVariance a θ) u).ofReal_comp

theorem R41_gaussianFactorD1_hasDerivAt (a θ u : ℝ) :
    HasDerivAt (R41_gaussianFactorD1 a θ) (R41_gaussianFactorD2 a θ u) u :=
  (R41_gaussianRawD1_hasDerivAt (tiltedVariance a θ) u).ofReal_comp

/-- Exact agreement in all three real-frequency jets at zero.
These are function identities in the tilt, so every tilt derivative of
the zero-frequency difference also vanishes. -/
theorem R41_frequency_zero_match (a : ℝ) :
    (fun θ => R41_trueCenteredFactor a θ 0) = (fun θ => R41_gaussianFactor a θ 0) ∧
    (fun θ => R41_trueCenteredFactorD1 a θ 0) = (fun θ => R41_gaussianFactorD1 a θ 0) ∧
    (fun θ => R41_trueCenteredFactorD2 a θ 0) = (fun θ => R41_gaussianFactorD2 a θ 0) := by
  refine ⟨?_,?_,?_⟩ <;> funext θ
  · rw [(R41_trueCenteredFactor_zero_jets a θ).1]
    simp [R41_gaussianFactor,R41_gaussianRaw]
  · rw [(R41_trueCenteredFactor_zero_jets a θ).2.1]
    simp [R41_gaussianFactorD1,R41_gaussianRawD1]
  · rw [(R41_trueCenteredFactor_zero_jets a θ).2.2]
    simp [R41_gaussianFactorD2,R41_gaussianRawD2,R41_gaussianRaw]

theorem R41_tilt_deriv_zero_frequency_match (a θ : ℝ) (j : ℕ) :
    iteratedDeriv j (fun η => R41_trueCenteredFactor a η 0-R41_gaussianFactor a η 0) θ=0 ∧
    iteratedDeriv j (fun η => R41_trueCenteredFactorD1 a η 0-R41_gaussianFactorD1 a η 0) θ=0 ∧
    iteratedDeriv j (fun η => R41_trueCenteredFactorD2 a η 0-R41_gaussianFactorD2 a η 0) θ=0 := by
  obtain ⟨h0,h1,h2⟩ := R41_frequency_zero_match a
  change iteratedDeriv j ((fun η => R41_trueCenteredFactor a η 0)-(fun η => R41_gaussianFactor a η 0)) θ=0 ∧
    iteratedDeriv j ((fun η => R41_trueCenteredFactorD1 a η 0)-(fun η => R41_gaussianFactorD1 a η 0)) θ=0 ∧
    iteratedDeriv j ((fun η => R41_trueCenteredFactorD2 a η 0)-(fun η => R41_gaussianFactorD2 a η 0)) θ=0
  rw [h0,h1,h2]
  simp [sub_self]

theorem R41_trueCenteredFactor_norm_bound (a θ u : ℝ) (hθ0 : 0≤θ) (hθ1 : θ<1) :
    ‖R41_trueCenteredFactor a θ u‖ ≤ 1/Real.sqrt (1+u^2) := by
  rw [← R41_trueCenteredFactor_eq_charFun a θ u hθ1]
  simpa using centeredTiltedSum_charFun_norm_le a θ u hθ0 hθ1 1

#print axioms R41_frequency_zero_match
#print axioms R41_tilt_deriv_zero_frequency_match
#print axioms R41_trueCenteredFactor_norm_bound
end StrongMaximalEndpoint
