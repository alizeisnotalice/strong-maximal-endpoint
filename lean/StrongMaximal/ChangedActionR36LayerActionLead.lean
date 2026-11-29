import StrongMaximal.ChangedActionR36LayerJetVariation
import StrongMaximal.ChangedActionR36FiniteActionBudget

namespace StrongMaximalEndpoint
open MeasureTheory

set_option maxHeartbeats 1600000 in
theorem R36_reference_action_expansion_on_next_layer (a μ : ℝ) (ha : 0 ≤ a) (ha3 : a≤3)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let v₀ := fun x => (referencePayoff a N t x).toReal
    let v₁ := fun x => (referencePayoff a N (t+1) x).toReal
    let K := fun c => ∫ z,v₀ (r-z) ∂incrementLaw c
    let b := actionMean a-a
    let V := tiltedVariance a 0+b^2
    let C := 8*R41_doobMomentPolyConst+a*Real.exp (a/16)
    (∀ x≤r, |deriv (deriv v₀) x|≤B₁*Real.exp ((1/16:ℝ)*(r-x))) →
    (∀ x≤r, ∃ d, HasDerivAt (deriv (deriv v₀)) d x ∧ |d|≤B₂*Real.exp ((1/16:ℝ)*(r-x))) →
    |deriv K a-actionP a*(-b*deriv v₁ r+(V/2)*deriv (deriv v₁) r)|≤
      actionP a*(8*B₂*Real.exp (a/8)*R41_doobMomentPolyConst+(|b| *B₁+(V/2)*B₂)*C) := by
  intro v₀ v₁ K b V C h₁ h₂
  have hp := actionP_pos a
  have hVa : 0≤tiltedVariance a 0 := by
    unfold tiltedVariance
    have h := tiltedActionP_nonneg a 0
    have q := sub_nonneg.mpr (tiltedActionP_le_one a 0)
    positivity
  have hV : 0≤V := add_nonneg hVa (sq_nonneg b)
  have hT := R36_actual_reference_action_from_third a μ ha ha3 hμ hN (t:=t) ht r B₂ hB₂ h₂
  obtain ⟨hD,hE⟩ := R36_reference_layer_jet_variations a μ ha hμ hN ht r B₁ B₂ hB₁ hB₂ h₁ h₂
  let P₀ := -b*deriv v₀ (r-a)+(V/2)*deriv (deriv v₀) (r-a)
  let P₁ := -b*deriv v₁ r+(V/2)*deriv (deriv v₁) r
  have hΔ : |P₀-P₁|≤(|b| *B₁+V/2*B₂)*C := by
    have e : P₀-P₁=b*(deriv v₁ r-deriv v₀ (r-a))+
        (V/2)*(deriv (deriv v₀) (r-a)-deriv (deriv v₁) r) := by unfold P₀ P₁; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (V/2),abs_of_nonneg (by positivity : 0≤V/2),
      abs_sub_comm (deriv (deriv v₀) (r-a))]
    have h₀ := mul_le_mul_of_nonneg_left hD (abs_nonneg b)
    have h₁ := mul_le_mul_of_nonneg_left hE (show 0≤V/2 by positivity)
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  have e : deriv K a-actionP a*P₁=(deriv K a-actionP a*P₀)+actionP a*(P₀-P₁) := by ring
  change |deriv K a-actionP a*P₁|≤_
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hp]
  have hh : |deriv K a-actionP a*P₀|≤8*actionP a*(B₂*Real.exp (a/8))*R41_doobMomentPolyConst := by
    have hForm : -b*deriv v₀ (r-a)+V*deriv (deriv v₀) (r-a)/2=P₀ := by unfold P₀; ring
    change |deriv K a-actionP a*(-b*deriv v₀ (r-a)+V*deriv (deriv v₀) (r-a)/2)|≤_ at hT
    rw [hForm] at hT
    exact hT
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hΔ hp.le)).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem R36_reference_action_leading_scalar
    {p b d V ν f R Q N θ y m a D E L₀ L₁ L₂ L₃ : ℝ}
    (hp : 0 < p) (hf : 0 < f) (hV : 0 ≤ V) (hv : V=ν+b^2) (hb : b=m-a)
    (hd : d=R+Q/N) (h₁ : |R-f|≤f*L₁) (h₂ : |E-θ*f|≤f*L₂)
    (h₃ : |ν*θ-(y-m)|≤L₃) (hD : |D-p*(b*d+(V/2)*E)|≤p*f*L₀)
    :
    |D-p*(f*(y-(2*a-m))/2+b*Q/N)|≤
      p*f*(L₀+|b| *L₁+(V/2)*L₂+(L₃+b^2*|θ|)/2) := by
  let X := b*d+(V/2)*E
  let Y := f*(y-(2*a-m))/2+b*Q/N
  have hh : X-Y=b*(R-f)+(V/2)*(E-θ*f)+(f/2)*((ν*θ-(y-m))+b^2*θ) := by
    unfold X Y
    rw [hd,hv,hb]
    ring
  have hθ : |(ν*θ-(y-m))+b^2*θ|≤L₃+b^2*|θ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact add_le_add h₃ le_rfl
  have hΔ : |X-Y|≤f*(|b| *L₁+(V/2)*L₂+(L₃+b^2*|θ|)/2) := by
    rw [hh]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul b,abs_mul (V/2),abs_of_nonneg (by positivity : 0≤V/2),
      abs_mul (f/2),abs_of_nonneg (by positivity : 0≤f/2)]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg b))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) (mul_le_mul_of_nonneg_left hθ (by positivity))).trans_eq (by ring)
  have e : D-p*Y=(D-p*X)+p*(X-Y) := by ring
  change |D-p*Y|≤_
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hp]
  exact (add_le_add hD (mul_le_mul_of_nonneg_left hΔ hp.le)).trans_eq (by ring)

#print axioms R36_reference_action_expansion_on_next_layer
#print axioms R36_reference_action_leading_scalar
end StrongMaximalEndpoint
