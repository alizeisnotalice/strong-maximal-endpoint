import StrongMaximal.ChangedActionPoisson

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_saddle_poisson_displacement {a θ B : ℝ}
    (ha : 0 ≤ a) (ha3 : a ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hb : 0 ≤ actionMean a-a) (hbB : actionMean a-a ≤ B*θ) :
    |saddleMean a θ - (2*a-actionMean a)| ≤ (2*B+17)*θ := by
  have hex : saddleMean a θ - (2*a-actionMean a) =
      (saddleMean a θ-actionMean a-actionVariance a*θ) +
        actionVariance a*θ + 2*(actionMean a-a) := by ring
  have hv0 : 0 ≤ actionVariance a := by
    unfold actionVariance
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (sq_nonneg a)
      (actionP_pos a).le) (sub_nonneg.mpr (actionP_le_one a)))
  have hv : actionVariance a ≤ 10 := by
    unfold actionVariance
    have hp := (actionP_pos a).le
    have hp1 := actionP_le_one a
    have hq := sub_nonneg.mpr hp1
    have hpa : actionP a*(1-actionP a) ≤ 1 := by
      calc
        _ ≤ 1*(1-actionP a) := mul_le_mul_of_nonneg_right hp1 hq
        _ ≤ 1 := by linarith
    have haa : a^2 ≤ 3^2 := pow_le_pow_left₀ ha ha3 _
    calc
      _ = 1+a^2*(actionP a*(1-actionP a)) := by ring
      _ ≤ 1+a^2*1 := add_le_add_right (mul_le_mul_of_nonneg_left hpa (sq_nonneg a)) 1
      _ ≤ 10 := by nlinarith
  have hA := saddleMean_quadratic ha ha3 hθ0 hθ
  have hS : 83*θ^2 ≤ 7*θ := by
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr hθ), hθ0]
  have hV : |actionVariance a*θ| ≤ 10*θ := by
    rw [abs_of_nonneg (mul_nonneg hv0 hθ0)]
    exact mul_le_mul_of_nonneg_right hv hθ0
  have hB : |2*(actionMean a-a)| ≤ 2*(B*θ) := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hb)]
    exact mul_le_mul_of_nonneg_left hbB (by norm_num)
  rw [hex]
  have hT := (abs_add_le (saddleMean a θ-actionMean a-actionVariance a*θ)
    (actionVariance a*θ)).trans (add_le_add hA hV)
  exact (abs_add_le _ _).trans ((add_le_add hT hB).trans (by linarith))

/-- The exact drift bound (15) for the paper's recursively defined Poisson
correction and true finite N terminal. -/
theorem R41_equation15_poisson_actual (a θ α B : ℝ) {s : ℕ → ℝ}
    (hs : Monotone s) {N p : ℕ} (hN : 0 < N) (hp : 9 ≤ p)
    (ha : 0 ≤ a) (ha3 : a ≤ 3) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (horizon : p+3 ≤ N)
    (hb : 0 ≤ actionMean a-a) (hbB : actionMean a-a ≤ B*θ)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+3:ℕ):ℝ)*θ^2)
    (hSmall : 2*R41_millsValueConst ≤ ((p+3:ℕ):ℝ)*θ^2) :
    let t := p+3
    let y := saddleMean a θ
    let ℓ := 2*a-actionMean a
    let r := (t:ℝ)*y
    let β := actionP a/8
    let M := 2*B+17
    α*(β*θ*(1-θ)*(y-ℓ)^2) -
      (α*β*M^2*(1+2*R41_millsValueConst))*θ/(t:ℝ) ≤
      R41_poissonSource a ℓ α s (p+2) r/(referencePayoff a N t r).toReal := by
  let y := saddleMean a θ
  let ℓ := 2*a-actionMean a
  let r := ((p+3:ℕ):ℝ)*y
  let β := actionP a/8
  let M := 2*B+17
  have hr : r = ((p+3:ℕ):ℝ)*saddleMean a θ := rfl
  have hf := R41_true_density_at_saddle a θ (by linarith) (k:=p+2) (by omega) hr
  have hfn : R41_referenceDensity a (p+3) r = R41_physicalDensity a 0 (p+2) r := rfl
  rw [← hfn] at hf
  have hsrc := R41_poissonSource_lower ha ℓ α hs (t:=p+2) (by omega) r
  have hR : r/((p+3:ℕ):ℝ) = y := by
    unfold r
    field_simp
  change α*β*R41_referenceDensity a (p+3) r*(r/((p+3:ℕ):ℝ)-ℓ)^2 ≤ _ at hsrc
  rw [hR] at hsrc
  exact R41_equation15_actual_of_source a θ hN hp (by rwa [abs_of_nonneg ha])
    hθ0 hθ horizon hCut hSkew hErr hWidth hSmall hr hf hα
    (by positivity [(actionP_pos a).le]) (by positivity)
    (R41_saddle_poisson_displacement ha ha3 hθ0.le hθ hb hbB) hsrc

#print axioms R41_saddle_poisson_displacement
#print axioms R41_equation15_poisson_actual
end StrongMaximalEndpoint
