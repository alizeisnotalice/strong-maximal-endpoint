import StrongMaximal.ChangedActionPoissonClosed

namespace StrongMaximalEndpoint
open scoped BigOperators

noncomputable def R36_bernoulliNormalizer (a θ : ℝ) : ℝ :=
  (1-actionP a)+actionP a*Real.exp (a*θ)

theorem R36_bernoulliNormalizer_pos (a θ : ℝ) :
    0 < R36_bernoulliNormalizer a θ := by
  unfold R36_bernoulliNormalizer
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (actionP_le_one a))
    (mul_pos (actionP_pos a) (Real.exp_pos _))

theorem R36_tilted_bernoulli_weights (a θ : ℝ) :
    R36_bernoulliNormalizer a θ * tiltedActionP a θ = actionP a*Real.exp (a*θ) ∧
    R36_bernoulliNormalizer a θ * (1-tiltedActionP a θ) = 1-actionP a := by
  have h : 1+actionP a*(Real.exp (a*θ)-1) = R36_bernoulliNormalizer a θ := by
    unfold R36_bernoulliNormalizer; ring
  have hB : R36_bernoulliNormalizer a θ ≠ 0 := (R36_bernoulliNormalizer_pos a θ).ne'
  have he : R36_bernoulliNormalizer a θ * tiltedActionP a θ = actionP a*Real.exp (a*θ) := by
    unfold tiltedActionP
    rw [h]
    field_simp
  exact ⟨he, by rw [mul_sub,mul_one,he]; unfold R36_bernoulliNormalizer; ring⟩

theorem R36_binWeight_tilt (a θ : ℝ) {n k : ℕ} (hk : k≤n) :
    (R36_bernoulliNormalizer a θ)^n*R36_binWeight n (tiltedActionP a θ) k =
      Real.exp (θ*(a*(k:ℝ)))*R36_binWeight n (actionP a) k := by
  let B := R36_bernoulliNormalizer a θ
  let p := actionP a
  let q := tiltedActionP a θ
  obtain ⟨hp,hq⟩ := R36_tilted_bernoulli_weights a θ
  change B*q = p*Real.exp (a*θ) at hp
  change B*(1-q) = 1-p at hq
  calc
    _ = (n.choose k:ℝ)*(B*q)^k*(B*(1-q))^(n-k) := by
      unfold R36_binWeight
      change B^n*((n.choose k:ℝ)*q^k*(1-q)^(n-k)) = _
      have he : B^n = B^k*B^(n-k) := by
        rw [← pow_add, show k+(n-k)=n by omega]
      rw [mul_pow,mul_pow,he]
      ac_rfl
    _ = _ := by
      rw [hp,hq,mul_pow, ← Real.exp_nat_mul]
      unfold R36_binWeight
      rw [show (k:ℝ)*(a*θ)=θ*(a*(k:ℝ)) by ring]
      unfold p
      ring

theorem R36_gamma_positive_tilt (j : ℕ) {θ : ℝ} (hθ : θ<1) (x : ℝ) :
    positiveGammaDensity j ((1-θ)*x) =
      (1-θ)^j*Real.exp (θ*x)*positiveGammaDensity j x := by
  have hs : 0 ≤ 1-θ := sub_nonneg.mpr hθ.le
  have hmax : max ((1-θ)*x) 0 = (1-θ)*max x 0 := by
    by_cases hx : 0≤x
    · rw [max_eq_left hx, max_eq_left (mul_nonneg hs hx)]
    · have hx' : x≤0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs hx'), mul_zero]
  unfold positiveGammaDensity
  rw [hmax,mul_pow,show -((1-θ)*x)=θ*x + -x by ring,Real.exp_add]
  ring

/-- Exact common tilt for arbitrary integer Gamma shape and binomial count.
The shape correction is a simple explicit power, not an asymptotic error. -/
theorem R36_mixedDensity_common_tilt (a : ℝ) {θ : ℝ} (hθ : θ<1)
    (j n : ℕ) (r : ℝ) :
    (R36_bernoulliNormalizer a θ)^n*
      R36_mixedDensity j n ((1-θ)*a) (tiltedActionP a θ) ((1-θ)*r) =
      (1-θ)^j*Real.exp (θ*r)*R36_mixedDensity j n a (actionP a) r := by
  unfold R36_mixedDensity
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_assoc, R36_binWeight_tilt a θ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show (1-θ)*r-(1-θ)*a*(k:ℝ)=(1-θ)*(r-a*(k:ℝ)) by ring,
    R36_gamma_positive_tilt j hθ]
  calc
    _ = (1-θ)^j*(Real.exp (θ*(a*(k:ℝ)))*Real.exp (θ*(r-a*(k:ℝ))))*
      (R36_binWeight n (actionP a) k*positiveGammaDensity j (r-a*k)) := by ring
    _ = _ := by rw [← Real.exp_add,show θ*(a*(k:ℝ))+θ*(r-a*(k:ℝ))=θ*r by ring]

theorem R36_mixedDensity_untwist (a : ℝ) {θ : ℝ} (hθ : θ<1)
    (j n : ℕ) (r : ℝ) :
    R36_mixedDensity j n a (actionP a) r =
      (R36_bernoulliNormalizer a θ)^n/((1-θ)^j*Real.exp (θ*r))*
        R36_mixedDensity j n ((1-θ)*a) (tiltedActionP a θ) ((1-θ)*r) := by
  have h := R36_mixedDensity_common_tilt a hθ j n r
  have hp : 0 < 1-θ := sub_pos.mpr hθ
  rw [div_mul_eq_mul_div, h]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

theorem R36_commonTilt_bern_pair (a θ : ℝ) :
    (R36_bernoulliNormalizer a θ)^2*(tiltedActionP a θ*(1-tiltedActionP a θ)) =
      actionP a*(1-actionP a)*Real.exp (θ*a) := by
  obtain ⟨h1,h2⟩ := R36_tilted_bernoulli_weights a θ
  calc
    _ = (R36_bernoulliNormalizer a θ*tiltedActionP a θ)*
        (R36_bernoulliNormalizer a θ*(1-tiltedActionP a θ)) := by ring
    _ = _ := by rw [h1,h2,mul_comm a θ]; ring

theorem R36_referenceDensity_pos {a : ℝ} (n : ℕ) {r : ℝ} (hr : 0<r) :
    0 < R41_referenceDensity a (n+3) r := by
  rw [R41_referenceDensity, R36_referenceDensity_eq_finite a (show 0<n+2 by omega)]
  unfold R36_mixedDensity
  let p := actionP a
  have hp : 0 < p := actionP_pos a
  have hq : 0 < 1-p := by
    unfold p actionP
    have hx := Real.exp_pos a
    rw [sub_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hterms (k : ℕ) : 0 ≤ R36_binWeight (n+3) p k*positiveGammaDensity (n+2) (r-a*k) :=
    mul_nonneg (by unfold R36_binWeight; positivity) (positiveGammaDensity_nonneg _ _)
  have hzero : 0 < R36_binWeight (n+3) p 0*positiveGammaDensity (n+2) (r-a*(0:ℕ)) := by
    simp [R36_binWeight,positiveGammaDensity,max_eq_left hr.le]
    positivity
  exact hzero.trans_le (Finset.single_le_sum (fun k _ => hterms k) (Finset.mem_range.mpr (by omega)))

/-- The exact ratio C_t/t in tilted Gamma/Binomial coordinates.
No derivative or asymptotic estimate is assumed or claimed here. -/
theorem R36_auxiliary_ratio_common_tilt (a : ℝ) {θ : ℝ} (hθ : θ<1)
    (n : ℕ) {r : ℝ} (hr : 0<r) :
    let s := 1-θ
    let q := tiltedActionP a θ
    let T := fun j k x => R36_mixedDensity j k (s*a) q (s*x)
    R36_actualPairFullDensity a n r / R41_referenceDensity a (n+3) r =
      s⁻¹^2*(T (n+4) (n+3) r / T (n+2) (n+3) r) +
      a^2*q*(1-q)*(T (n+2) (n+1) (r-a) / T (n+2) (n+3) r) := by
  let s := 1-θ
  let p := actionP a
  let q := tiltedActionP a θ
  let B := R36_bernoulliNormalizer a θ
  let E := Real.exp (θ*r)
  let U := B^(n+3)/(s^(n+2)*E)
  let T := fun j k x => R36_mixedDensity j k (s*a) q (s*x)
  let f := R41_referenceDensity a (n+3) r
  have hs : 0 < s := sub_pos.mpr hθ
  have hB : 0 < B := R36_bernoulliNormalizer_pos a θ
  have hE : 0 < E := Real.exp_pos _
  have hU : 0 < U := by unfold U; positivity
  have hf : 0 < f := R36_referenceDensity_pos n hr
  have e0 : f = U*T (n+2) (n+3) r := by
    unfold f
    rw [R41_referenceDensity, R36_referenceDensity_eq_finite a (show 0<n+2 by omega)]
    exact R36_mixedDensity_untwist a hθ (n+2) (n+3) r
  have hT : T (n+2) (n+3) r ≠ 0 := by
    intro h
    rw [e0,h,mul_zero] at hf
    exact (lt_irrefl _) hf
  have e1 : R36_mixedDensity (n+4) (n+3) a p r = U*s⁻¹^2*T (n+4) (n+3) r := by
    rw [R36_mixedDensity_untwist a hθ (n+4) (n+3) r]
    congr 1
    change B^(n+3)/(s^(n+4)*E) = B^(n+3)/(s^(n+2)*E)*s⁻¹^2
    rw [show n+4=n+2+2 by omega, pow_add]
    field_simp [hs.ne',hE.ne']
    exact (pow_add s (n+2) 2).symm
  have e2 : p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a) =
      U*(q*(1-q))*T (n+2) (n+1) (r-a) := by
    rw [R36_mixedDensity_untwist a hθ (n+2) (n+1) (r-a)]
    change p*(1-p)*(B^(n+1)/(s^(n+2)*Real.exp (θ*(r-a)))*T _ _ _) = _
    rw [show θ*(r-a)=θ*r-θ*a by ring, Real.exp_sub]
    have he : 0 < Real.exp (θ*a) := Real.exp_pos _
    have hmul : B^2*(q*(1-q)) = p*(1-p)*Real.exp (θ*a) :=
      R36_commonTilt_bern_pair a θ
    calc
      _ = (B^(n+1)/(s^(n+2)*E))*(p*(1-p)*Real.exp (θ*a))*T _ _ _ := by
        change p*(1-p)*(B^(n+1)/(s^(n+2)*(E/Real.exp (θ*a)))*T _ _ _) = _
        field_simp [hs.ne',hE.ne',he.ne']
        <;> ring
      _ = _ := by
        rw [← hmul]
        unfold U
        rw [show n+3=n+1+2 by omega,pow_add]
        ring
  change R36_actualPairFullDensity a n r / f =
    s⁻¹^2*(T (n+4) (n+3) r / T (n+2) (n+3) r) +
      a^2*q*(1-q)*(T (n+2) (n+1) (r-a) / T (n+2) (n+3) r)
  have hh : R36_actualPairFullDensity a n r =
      R36_mixedDensity (n+4) (n+3) a p r +
      a^2*(p*(1-p)*R36_mixedDensity (n+2) (n+1) a p (r-a)) := by
    unfold R36_actualPairFullDensity p
    ring
  rw [hh,e0,e1,e2]
  field_simp [hU.ne',hT]
  <;> ring

#print axioms R36_auxiliary_ratio_common_tilt
#print axioms R36_referenceDensity_pos
#print axioms R36_commonTilt_bern_pair
#print axioms R36_mixedDensity_common_tilt
end StrongMaximalEndpoint
