import StrongMaximal.ChangedActionR43LinearGapJetProduct

namespace StrongMaximalEndpoint
open Filter
open scoped ContDiff Topology

set_option maxHeartbeats 6200000 in
/-- Exact G jets in physical coordinates. The correction floor is retained
in the function and has no spatial derivatives. -/
theorem R43_actual_linear_gap_jet_product (a μ q ℓ α κ : ℝ) (N n : ℕ) (s : ℕ→ℝ)
    (hN : 0< N) (hn : 0< n) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0< q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let f := R41_referenceDensity a t
    let A := fun u => R43_trueDeficit a N t (r+u)
    let Q := fun u => R41_poissonPotential a ℓ α s t (r+u)/A u
    let G := fun u => R43_earlyLinearGap a ℓ α μ κ s N t (r+u)
    let σ := 1-Q 0
    let av := fun j => q*iteratedDeriv j A 0/(q^j*f r)
    let b := fun j => -iteratedDeriv j Q 0/q^j
    R43_earlyMillsConst/(T*q^2)≤1/2 →
    ContDiffAt ℝ 3 G 0 ∧
    deriv G 0/f r=σ*av 1+b 1*av 0 ∧
    iteratedDeriv 2 G 0/(q*f r)=σ*av 2+2*b 1*av 1+b 2*av 0 ∧
    iteratedDeriv 3 G 0/(q^2*f r)=σ*av 3+3*b 1*av 2+3*b 2*av 1+b 3*av 0 := by
  intro t T r f A Q G σ av b hM
  let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/f (r+u)
  let h := fun u => A u/f (r+u)
  let floor := (κ-(μ-actionMean a))*T/(N:ℝ)
  have hh : 0< h 0 := by
    have hp : 0<R43_trueDeficit a N t r/f r := (R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled
      hGate hCut hSkew hErr hM).1
    change 0<R43_trueDeficit a N t (r+0)/f (r+0)
    rw [add_zero]
    exact hp
  have hf : f r≠0 := by
    intro hf
    have e : h 0=0 := by unfold h; rw [add_zero,hf,div_zero]
    exact hh.ne' e
  have hA₀ : A 0≠0 := by
    intro hA
    have e : h 0=0 := by unfold h; rw [hA,zero_div]
    exact hh.ne' e
  have hfc : Continuous (fun u : ℝ => f (r+u)) :=
    (R36_density_continuous a (show 2≤ t by unfold t; omega)).comp (continuous_const.add continuous_id)
  have hf₀ : f (r+0)≠0 := by simpa only [add_zero] using hf
  have hQe : Q=ᶠ[𝓝 0] B/h := by
    filter_upwards [hfc.continuousAt.eventually_ne hf₀] with u hu
    change R41_poissonPotential a ℓ α s t (r+u)/A u=
      (R41_poissonPotential a ℓ α s t (r+u)/f (r+u))/(A u/f (r+u))
    exact (div_div_div_cancel_right₀ hu _ _).symm
  have hA : ContDiffAt ℝ 3 A 0 :=
    (R43_actual_deficit_exponential_jets a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr).1
  have hB : ContDiffAt ℝ 3 B 0 :=
    R43_potential_ratio_contDiffAt a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
  have hhc : ContDiffAt ℝ 3 h 0 :=
    (R43_contact_relative_deficit_spatial_recurrence a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr).1
  have hQ : ContDiffAt ℝ 3 Q 0 := (hB.div hhc hh.ne').congr_of_eventuallyEq hQe
  have he : G=ᶠ[𝓝 0] fun u => (1-Q u)*A u-floor := by
    filter_upwards [hA.continuousAt.eventually_ne hA₀] with u hu
    unfold G
    rw [R43_earlyLinearGap_exact]
    change A u-R41_poissonPotential a ℓ α s t (r+u)-floor=
      (1-R41_poissonPotential a ℓ α s t (r+u)/A u)*A u-floor
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hu]
  exact R43_linear_gap_jet_product A Q G q (f r) floor hA hQ hq.ne' hf he

#print axioms R43_actual_linear_gap_jet_product
end StrongMaximalEndpoint
