import StrongMaximal.ChangedActionR43ContactQuotient

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

set_option maxHeartbeats 4000000 in
/-- Exact quotient recurrence for the first three contact derivatives. The
convolutions use the signed terminal weight at one fixed tilt. -/
theorem R43_contact_quotient_spatial_recurrence (N : ℕ) (q : ℝ) (hq : 0<q)
    (g : ℝ→ℝ) (hg : ContDiff ℝ 4 g) (hg₀ : g 0≠0) (B : ℕ→ℝ)
    (hB : ∀ j≤4, 0≤B j) (hb : ∀ j≤4, ∀ x, |iteratedDeriv j g x|≤B j) :
    let W := R43_signedLeftWeight N q
    let J := fun x => ∫ u : ℝ in Ioi 0,W u*g (x-u)
    let h := J/g
    ContDiffAt ℝ 3 h 0 ∧ ∀ j≤3, g 0*iteratedDeriv j h 0=
      (∫ u : ℝ in Ioi 0,W u*iteratedDeriv j g (-u))-
        ∑ i ∈ Finset.range j, (j.choose i:ℝ)*iteratedDeriv i h 0*iteratedDeriv (j-i) g 0 := by
  intro W J h
  have hTower := R43_signed_left_convolution_tower N 4 q hq g (by simpa only [Nat.cast_ofNat] using hg) B hB hb
  have hJ : ContDiff ℝ 3 J := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j hj
    have h₀ : j≤3 := by exact_mod_cast hj
    have h₁ : j+1≤4 := by omega
    have h₂ : j≤4 := by omega
    have hc₁ : Continuous (iteratedDeriv j g) := by
      exact hg.continuous_iteratedDeriv j (by exact_mod_cast h₂)
    have hc₂ : Continuous (iteratedDeriv (j+1) g) := by
      exact hg.continuous_iteratedDeriv (j+1) (by exact_mod_cast h₁)
    have hD (x : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g x) x := by
      rw [iteratedDeriv_succ]
      have h := hg.differentiable_iteratedDeriv j (by exact_mod_cast (show j<4 by omega))
      exact (h x).hasDerivAt
    rw [funext (hTower j h₂)]
    intro x
    exact (R43_signed_left_convolution_derivative N q x (B j) (B (j+1)) hq (hB j h₂)
      (hB (j+1) h₁) _ _ hc₁ hc₂ hD (hb j h₂) (hb (j+1) h₁)).differentiableAt
  have hg' : ContDiff ℝ 3 g := hg.of_le (by norm_num)
  have hh : ContDiffAt ℝ 3 h 0 := by
    exact hJ.contDiffAt.div hg'.contDiffAt hg₀
  have he : (h*g)=ᶠ[𝓝 0] J := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne hg₀] with x hx
    change (J x/g x)*g x=J x
    field_simp [hx]
  refine ⟨hh,?_⟩
  intro j hj
  have Hj : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have hmul := iteratedDeriv_mul (hh.of_le Hj) (hg'.contDiffAt.of_le Hj)
  rw [he.iteratedDeriv_eq j,hTower j (by omega),Finset.sum_range_succ] at hmul
  simp only [zero_sub,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero] at hmul
  nlinarith only [hmul]

set_option maxHeartbeats 4400000 in
theorem R43_contact_relative_deficit_spatial_recurrence (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let W := R43_signedLeftWeight N q
    let h := fun x => R43_trueDeficit a N t (r+x)/R41_referenceDensity a t (r+x)
    ContDiffAt ℝ 3 h 0 ∧ ∀ j≤3, g 0*iteratedDeriv j h 0=
      (∫ u : ℝ in Ioi 0,W u*iteratedDeriv j g (-u))-
        ∑ i ∈ Finset.range j, (j.choose i:ℝ)*iteratedDeriv i h 0*iteratedDeriv (j-i) g 0 := by
  intro t r g W h
  let J := fun x => ∫ u : ℝ in Ioi 0,W u*g (x-u)
  let τ := Real.sqrt (t:ℝ)
  let B := fun j : ℕ => 32*R41_densityConst j/τ^(j+1)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold t; positivity)
  have hg₀ : 0<g 0 := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/τ).trans_le
    (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  obtain ⟨hC,hB⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hB₀ (j : ℕ) (_ : j≤4) : 0≤B j := by unfold B R41_densityConst; positivity [Real.pi_pos]
  have hq₁ : -q<1 := by linarith only [hq]
  let A := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hA : 0<A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hq₁).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hq₁)) (weightExp_ne_top _))
  have hEq : h=J/g := by
    funext x
    have e := R43_fixed_left_tilt_displacement a μ q x ha hμ hq hN (k:=n+15) (by omega)
    simp only [show n+15+1=n+16 by omega] at e
    change R41_referenceDensity a t (r+x)=A*Real.exp (q*x)*g x ∧
      R43_trueDeficit a N t (r+x)=(A*Real.exp (q*x))*J x at e
    change R43_trueDeficit a N t (r+x)/R41_referenceDensity a t (r+x)=J x/g x
    rw [e.1,e.2,mul_div_mul_left _ _ (mul_pos hA (Real.exp_pos _)).ne']
  rw [hEq]
  exact R43_contact_quotient_spatial_recurrence N q hq g hC hg₀.ne' B hB₀ hB

#print axioms R43_contact_quotient_spatial_recurrence
#print axioms R43_contact_relative_deficit_spatial_recurrence
end StrongMaximalEndpoint
