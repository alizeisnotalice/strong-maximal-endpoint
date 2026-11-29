import StrongMaximal.ChangedActionR43LinearBuffersNumeric
import StrongMaximal.ChangedActionR43ActualDeficitAllRates

namespace StrongMaximalEndpoint

set_option maxHeartbeats 7400000 in
/-- The actual early-left linearized gap has the 3d and 6d contact
buffers, under the explicit normalized phase/deficit smallness budgets. -/
theorem R43_actual_linear_contact_buffers
    (a μ q ℓ α κ e η : ℝ) (N n : ℕ) (s : ℕ→ℝ)
    (hN : 0< N) (hn : 0< n) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0< q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ))
    (he : 0≤ e) (he' : e≤1) (hη : 0≤η) (hη' : η≤1) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let K := T*tiltedVariance a (-q)*q^2
    let f := R41_referenceDensity a t
    let A := fun u => R43_trueDeficit a N t (r+u)
    let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/f (r+u)
    let h := fun u => A u/f (r+u)
    let Q := fun u => R41_poissonPotential a ℓ α s t (r+u)/A u
    let G := fun u => R43_earlyLinearGap a ℓ α μ κ s N t (r+u)
    let σ := 1-Q 0
    let d := Q 0/K
    R43_earlyMillsConst/(T*q^2)≤1/2 → 0< B 0 → 0≤ Q 0 → Q 0≤1 → 1≤ K → 2*e+20/K≤η →
    |K*deriv h 0/(q*h 0)-1|≤ e → |K*deriv B 0/(q*B 0)+2|≤ e →
    |K*iteratedDeriv 2 h 0/(q^2*h 0)|≤ e → |K*iteratedDeriv 2 B 0/(q^2*B 0)|≤ e →
    |K*iteratedDeriv 3 h 0/(q^3*h 0)|≤ e → |K*iteratedDeriv 3 B 0/(q^3*B 0)|≤ e →
    (∀ j≤3, |q*iteratedDeriv j A 0/(q^j*f r)-1|≤η) →
    |deriv G 0/f r-(σ+3*d)|≤η*(σ+5*d) ∧
    |iteratedDeriv 2 G 0/(q*f r)-(σ+6*d)|≤η*(σ+12*d) ∧
    |iteratedDeriv 3 G 0/(q^2*f r)|≤2*σ+460*d := by
  intro t T r K f A B h Q G σ d hM hB hQ hQ' hK hηK hx hy hX hY hX₃ hY₃ hA
  let aV := fun j => q*iteratedDeriv j A 0/(q^j*f r)
  let b := fun j => -iteratedDeriv j Q 0/q^j
  let x := K*deriv h 0/(q*h 0)
  let y := K*deriv B 0/(q*B 0)
  let X := K*iteratedDeriv 2 h 0/(q^2*h 0)
  let Y := K*iteratedDeriv 2 B 0/(q^2*B 0)
  let X₃ := K*iteratedDeriv 3 h 0/(q^3*h 0)
  let Y₃ := K*iteratedDeriv 3 B 0/(q^3*B 0)
  obtain ⟨hb₁,hb₂,hb₃⟩ := R43_actual_contact_scaled_quotient_jets a μ q ℓ α N n s hN hn ha hμ hq hq'
    hscaled hGate hCut hSkew hErr hM hB
  obtain ⟨_,hG₁,hG₂,hG₃⟩ := R43_actual_linear_gap_jet_product a μ q ℓ α κ N n s hN hn ha hμ hq hq'
    hscaled hGate hCut hSkew hErr hM
  have hb₁' : b 1=(Q 0/K)*(x-y) := by
    unfold b
    rw [iteratedDeriv_one,pow_one]
    exact hb₁
  have hb₃' : b 3=(Q 0/K)*(X₃-Y₃)-3*b 1*X/K-3*b 2*x/K := by
    simp only [b,iteratedDeriv_one,pow_one]
    exact hb₃
  exact R43_linear_buffers_combined_numeric (Q 0) K e η x y X Y X₃ Y₃ (aV 0) (aV 1) (aV 2) (aV 3)
    (b 1) (b 2) (b 3) (deriv G 0/f r) (iteratedDeriv 2 G 0/(q*f r)) (iteratedDeriv 3 G 0/(q^2*f r))
    hQ hQ' hK he he' hη hη' hηK hx hy hX hY hX₃ hY₃
    (hA 0 (by decide)) (hA 1 (by decide)) (hA 2 (by decide)) (hA 3 (by decide))
    hb₁' hb₂ hb₃' hG₁ hG₂ hG₃

#print axioms R43_actual_linear_contact_buffers
end StrongMaximalEndpoint
