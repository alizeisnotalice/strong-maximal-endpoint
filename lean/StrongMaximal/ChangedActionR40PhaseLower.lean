import StrongMaximal.ChangedActionR43LateLeftComplete
import StrongMaximal.ChangedActionReferenceMills
import StrongMaximal.ChangedActionR44Matched

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem R40_poisson_lower {a : ℝ} (ha : 0≤a) (ℓ r : ℝ) (n : ℕ) :
    (actionP a/8)*((n+3:ℕ):ℝ)*R41_referenceDensity a (n+3) r*
      (r/((n+3:ℕ):ℝ)-ℓ)^2≤R41_poisson a ℓ (n+3) r := by
  rw [R36_poisson_closed_pointwise ha ℓ n r]
  unfold R36_closedPoisson
  have hH : 0≤R36_harmonic (n+3)-1 := by
    apply sub_nonneg.mpr
    unfold R36_harmonic
    have H := Finset.single_le_sum (f:=fun i : ℕ => 1/((i:ℝ)+1))
      (fun i hi => by positivity) (show 0∈Finset.range (n+3) by simp)
    simpa using H
  have hPa : 0≤actionP a := (actionP_pos a).le
  have hQa := sub_nonneg.mpr (actionP_le_one a)
  have hG : 0≤R36_actualPairFullDensity a n r := by
    unfold R36_actualPairFullDensity
    exact add_nonneg (R36_mixedDensity_nonneg _ _ _ _ _ hPa hQa)
      (mul_nonneg (by positivity) (R36_mixedDensity_nonneg _ _ _ _ _ hPa hQa))
  have H := mul_nonneg (show 0≤actionP a/8 by positivity) (mul_nonneg hG hH)
  nlinarith only [H]

set_option maxHeartbeats 1800000 in
/-- Exact phase lower bound at the physical saddle, including finite
terminal versus infinite-terminal normalization. -/
theorem R40_right_phase_lower (a θ α K : ℝ) (s : ℕ→ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha0 : 0≤a) (ha : a≤3) (hα : 0≤α) (hK : 0≤K)
    (hθ : 0<θ) (hθ1 : θ≤1/12) (htN : p+3≤N) (hs : 0 ≤ s (p+3))
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4≤((p+3:ℕ):ℝ)*θ^2) (hSmall : 2*R41_millsValueConst≤((p+3:ℕ):ℝ)*θ^2)
    (hMatch : |saddleMean a 0-matchedEll a|≤K*θ) :
    let T := ((p+3:ℕ):ℝ)
    let r := T*saddleMean a θ
    α*T*exactSaddleCorrection a θ-α*(K+13)^2*(1+2*R41_millsValueConst)*θ ≤
      R41_actualPhase a (matchedEll a) α s N (p+3) r := by
  intro T r
  let y := saddleMean a θ
  let d := y-matchedEll a
  let f := R41_referenceDensity a (p+3) r
  let G := R41_poissonPotential a (matchedEll a) α s (p+3) r
  let V := (referencePayoff a N (p+3) r).toReal
  have hT : 0<T := by unfold T; positivity
  have ht : θ<1 := by linarith
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hM := R41_saddleMean_window a 0 θ ha' le_rfl hθ.le hθ1
  have hD : |d|≤(K+13)*θ := by
    unfold d y
    rw [show saddleMean a θ-matchedEll a =
        (saddleMean a θ-saddleMean a 0)+(saddleMean a 0-matchedEll a) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ saddleMean a θ-saddleMean a 0 by linarith only [hM.1,hθ])]
    nlinarith only [hM.2,hMatch]
  have hF := R41_true_density_at_saddle a θ ht (k:=p+2) (by omega) (r:=r)
    (by simp only [r,T,y,show p+2+1=p+3 by omega])
  simp only [show p+2+1=p+3 by omega] at hF
  have hγ : (α*T)*(actionP a/8)*f*d^2≤G := by
    have eq : r/T=y := by dsimp [r,T,y]; field_simp
    have hJ := R40_poisson_lower ha0 (matchedEll a) r p
    change (actionP a/8)*T*f*(r/T-matchedEll a)^2≤_ at hJ
    rw [eq] at hJ
    have H := mul_le_mul_of_nonneg_left hJ hα
    have hf : 0≤f := (R41_referenceDensity_bounds ha0 (p+3) r).1
    have h := mul_nonneg hs hf
    unfold G R41_poissonPotential d
    nlinarith only [H,h]
  have hp8 : 0≤actionP a/8 := by positivity [actionP_pos a]
  have he := R41_equation15_actual_of_source a θ hN hp ha' hθ hθ1 htN
    hCut hSkew hErr hWidth hSmall (show r=((p+3:ℕ):ℝ)*saddleMean a θ from rfl)
    (show f=_ from hF) (show 0≤α*T by positivity) hp8 (show 0≤K+13 by positivity) hD hγ
  have hMV : 0≤R41_millsValueConst := by unfold R41_millsValueConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos]
  have hP : actionP a/8≤1 := by linarith [actionP_le_one a]
  have hC := mul_le_mul_of_nonneg_right hP (show 0≤α*(K+13)^2*(1+2*R41_millsValueConst)*θ by positivity)
  have hL : α*T*exactSaddleCorrection a θ-α*(K+13)^2*(1+2*R41_millsValueConst)*θ≤
      α*T*exactSaddleCorrection a θ-α*(actionP a/8)*(K+13)^2*(1+2*R41_millsValueConst)*θ := by
    nlinarith only [hC]
  refine hL.trans ?_
  change _≤G/V
  refine le_trans ?_ he
  unfold exactSaddleCorrection d y
  change _ ≤ (α*T)*(actionP a/8*θ*(1-θ)*(saddleMean a θ-matchedEll a)^2) -
    ((α*T)*(actionP a/8)*(K+13)^2*(1+2*R41_millsValueConst))*θ/T
  have ex : ((α*T)*(actionP a/8)*(K+13)^2*(1+2*R41_millsValueConst))*θ/T=
      α*(actionP a/8)*(K+13)^2*(1+2*R41_millsValueConst)*θ := by field_simp <;> ring
  rw [ex]

#print axioms R40_poisson_lower
#print axioms R40_right_phase_lower
end StrongMaximalEndpoint
