import StrongMaximal.ChangedActionR43UniformContactPhase
import StrongMaximal.ChangedActionR43ContactHigherError

namespace StrongMaximalEndpoint
open Filter
open scoped ContDiff Topology

private theorem R43_quotient_jets_scale_numeric (Q B h B₁ B₂ B₃ h₁ h₂ h₃ Q₁ Q₂ Q₃ K q : ℝ)
    (hB : B≠0) (hh : h≠0) (hK : K≠0) (hq : q≠0)
    (e₀ : B=Q*h)
    (e₁ : h*Q₁=B₁-Q*h₁)
    (e₂ : h*Q₂=B₂-Q*h₂-2*Q₁*h₁)
    (e₃ : h*Q₃=B₃-Q*h₃-3*Q₁*h₂-3*Q₂*h₁) :
    let x := K*h₁/(q*h)
    let y := K*B₁/(q*B)
    let X := K*h₂/(q^2*h)
    let Y := K*B₂/(q^2*B)
    let X₃ := K*h₃/(q^3*h)
    let Y₃ := K*B₃/(q^3*B)
    let b₁ := -Q₁/q
    let b₂ := -Q₂/q^2
    let b₃ := -Q₃/q^3
    b₁=(Q/K)*(x-y) ∧
    b₂=(Q/K)*(X-Y-2*(x-y)*x/K) ∧
    b₃=(Q/K)*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K := by
  intro x y X Y X₃ Y₃ b₁ b₂ b₃
  have hQ : Q≠0 := by
    intro h
    rw [h,zero_mul] at e₀
    exact hB e₀
  have g₁ : Q₁=(B₁-Q*h₁)/h := by
    apply (eq_div_iff hh).2
    linarith only [e₁]
  have g₂ : Q₂=(B₂-Q*h₂-2*Q₁*h₁)/h := by
    apply (eq_div_iff hh).2
    linarith only [e₂]
  have g₃ : Q₃=(B₃-Q*h₃-3*Q₁*h₂-3*Q₂*h₁)/h := by
    apply (eq_div_iff hh).2
    linarith only [e₃]
  constructor
  · unfold b₁ x y
    rw [g₁,e₀]
    field_simp [hQ,hh,hK,hq] <;> ring
  constructor
  · unfold b₂ X Y x y
    rw [g₂,g₁,e₀]
    field_simp [hQ,hh,hK,hq] <;> ring
  · unfold b₃ X₃ Y₃ b₁ X b₂ x
    rw [g₃,e₀]
    field_simp [hQ,hh,hK,hq] <;> ring

/-- Exact first, second and third jets of 1−B/h in contact units, using
only local C³. This specializes to the true potential/deficit ratio
without differentiating the saddle parameter or any exponential remainder. -/
theorem R43_quotient_all_scaled_jets (B h : ℝ→ℝ) (K q : ℝ)
    (hB : ContDiffAt ℝ 3 B 0) (hh : ContDiffAt ℝ 3 h 0)
    (hB₀ : B 0≠0) (hh₀ : h 0≠0) (hK : K≠0) (hq : q≠0) :
    let Q := B/h
    let x := K*deriv h 0/(q*h 0)
    let y := K*deriv B 0/(q*B 0)
    let X := K*iteratedDeriv 2 h 0/(q^2*h 0)
    let Y := K*iteratedDeriv 2 B 0/(q^2*B 0)
    let X₃ := K*iteratedDeriv 3 h 0/(q^3*h 0)
    let Y₃ := K*iteratedDeriv 3 B 0/(q^3*B 0)
    let b₁ := -deriv Q 0/q
    let b₂ := -iteratedDeriv 2 Q 0/q^2
    let b₃ := -iteratedDeriv 3 Q 0/q^3
    b₁=(Q 0/K)*(x-y) ∧
    b₂=(Q 0/K)*(X-Y-2*(x-y)*x/K) ∧
    b₃=(Q 0/K)*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K := by
  intro Q x y X Y X₃ Y₃ b₁ b₂ b₃
  have H := (R43_spatial_ratio_jet_recurrence_at B h hB hh hh₀).2
  change ∀ j≤3, h 0*iteratedDeriv j Q 0=iteratedDeriv j B 0-
    ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i Q 0*iteratedDeriv (j-i) h 0 at H
  have e₀ := H 0 (by decide)
  have e₁ := H 1 (by decide)
  have e₂ := H 2 (by decide)
  have e₃ := H 3 (by decide)
  norm_num [Finset.sum_range_succ,Nat.choose] at e₀ e₁ e₂ e₃
  exact R43_quotient_jets_scale_numeric (Q 0) (B 0) (h 0) (deriv B 0) (iteratedDeriv 2 B 0)
    (iteratedDeriv 3 B 0) (deriv h 0) (iteratedDeriv 2 h 0) (iteratedDeriv 3 h 0)
    (deriv Q 0) (iteratedDeriv 2 Q 0) (iteratedDeriv 3 Q 0) K q hB₀ hh₀ hK hq
    (by linarith only [e₀]) e₁ (by linarith only [e₂]) (by linarith only [e₃])

set_option maxHeartbeats 5200000 in
theorem R43_actual_contact_scaled_quotient_jets (a μ q ℓ α : ℝ) (N n : ℕ)
    (s : ℕ→ℝ) (hN : 0<N) (hn : 0<n) (ha : 0≤ a)
    (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let K := T*tiltedVariance a (-q)*q^2
    let f := R41_referenceDensity a t
    let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/f (r+u)
    let h := fun u => R43_trueDeficit a N t (r+u)/f (r+u)
    let Q := fun u => R41_poissonPotential a ℓ α s t (r+u)/R43_trueDeficit a N t (r+u)
    let x := K*deriv h 0/(q*h 0)
    let y := K*deriv B 0/(q*B 0)
    let X := K*iteratedDeriv 2 h 0/(q^2*h 0)
    let Y := K*iteratedDeriv 2 B 0/(q^2*B 0)
    let X₃ := K*iteratedDeriv 3 h 0/(q^3*h 0)
    let Y₃ := K*iteratedDeriv 3 B 0/(q^3*B 0)
    let b₁ := -deriv Q 0/q
    let b₂ := -iteratedDeriv 2 Q 0/q^2
    let b₃ := -iteratedDeriv 3 Q 0/q^3
    R43_earlyMillsConst/(T*q^2)≤1/2 → 0<B 0 →
    b₁=(Q 0/K)*(x-y) ∧
    b₂=(Q 0/K)*(X-Y-2*(x-y)*x/K) ∧
    b₃=(Q 0/K)*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K := by
  intro t T r K f B h Q x y X Y X₃ Y₃ b₁ b₂ b₃ hM hB
  have hh : 0<h 0 := by
    have hh := (R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled
      hGate hCut hSkew hErr hM).1
    simpa only [h,add_zero] using hh
  have hK : 0<K := by
    have hV := R43_negative_saddle_variance_floor a q hq.le hq'
    have hV' : 0<tiltedVariance a (-q) := (by norm_num : (0:ℝ)<1/4).trans_le hV
    unfold K T t; positivity
  have hBc : ContDiffAt ℝ 3 B 0 :=
    R43_potential_ratio_contDiffAt a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
  have hhc : ContDiffAt ℝ 3 h 0 :=
    (R43_contact_relative_deficit_spatial_recurrence a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr).1
  have hf : f r≠0 := by
    intro hf
    have e : h 0=0 := by unfold h; rw [add_zero,hf,div_zero]
    exact hh.ne' e
  have hfc : Continuous (fun u : ℝ => f (r+u)) :=
    (R36_density_continuous a (show 2≤t by unfold t; omega)).comp (continuous_const.add continuous_id)
  have hf₀ : f (r+0)≠0 := by simpa only [add_zero] using hf
  have he : Q=ᶠ[𝓝 0] B/h := by
    filter_upwards [hfc.continuousAt.eventually_ne hf₀] with u hu
    change R41_poissonPotential a ℓ α s t (r+u)/R43_trueDeficit a N t (r+u)=
      (R41_poissonPotential a ℓ α s t (r+u)/f (r+u))/(R43_trueDeficit a N t (r+u)/f (r+u))
    exact (div_div_div_cancel_right₀ hu _ _).symm
  have h₁ : deriv Q 0=deriv (B/h) 0 := by
    simpa only [iteratedDeriv_one] using he.iteratedDeriv_eq 1
  change -deriv Q 0/q=(Q 0/K)*(x-y) ∧
    -iteratedDeriv 2 Q 0/q^2=(Q 0/K)*(X-Y-2*(x-y)*x/K) ∧
    -iteratedDeriv 3 Q 0/q^3=(Q 0/K)*(X₃-Y₃)-3*(-deriv Q 0/q)*X/K-3*(-iteratedDeriv 2 Q 0/q^2)*x/K
  rw [he.eq_of_nhds,h₁,he.iteratedDeriv_eq 2,he.iteratedDeriv_eq 3]
  exact R43_quotient_all_scaled_jets B h K q hBc hhc hB.ne' hh.ne' hK.ne' hq.ne'

#print axioms R43_actual_contact_scaled_quotient_jets
#print axioms R43_quotient_all_scaled_jets
end StrongMaximalEndpoint
