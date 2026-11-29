import StrongMaximal.ChangedActionPoissonPrefixSum

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

theorem R36_convolution_lintegral_test (μ : Measure ℝ) [SFinite μ]
    {q F : ℝ → ℝ≥0∞} (hq : Measurable q) (hF : Measurable F) :
    (∫⁻ r : ℝ, (∫⁻ z, q (r-z) ∂μ)*F r) =
      ∫⁻ z, ∫⁻ r : ℝ, q r*F (z+r) ∂volume ∂μ := by
  have hprod : Measurable (fun p : ℝ×ℝ => q (p.2-p.1)*F p.2) := by fun_prop
  calc
    _ = ∫⁻ r : ℝ, ∫⁻ z, q (r-z)*F r ∂μ := by
      apply lintegral_congr
      intro r
      exact (lintegral_mul_const _ (hq.comp (measurable_const.sub measurable_id))).symm
    _ = ∫⁻ z, ∫⁻ r : ℝ, q (r-z)*F r ∂volume ∂μ :=
      lintegral_lintegral_swap ((hprod.comp (by fun_prop : Measurable Prod.swap)).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [← lintegral_add_right_eq_self (fun r => q (r-z)*F r) z]
      apply lintegral_congr
      intro r
      rw [add_sub_cancel_right, add_comm r z]

noncomputable def R36_poissonTest (a ℓ : ℝ) (t : ℕ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, ENNReal.ofReal (R41_poisson a ℓ t r)*F r

theorem R36_poisson_test_step {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    R36_poissonTest a ℓ (t+1) F =
      (∫⁻ z, R36_poissonTest a ℓ t (fun r => F (z+r)) ∂incrementLaw a) +
      (∫⁻ r : ℝ, ENNReal.ofReal ((actionP a/8)*R41_referenceDensity a (t+1) r*
        (r/((t+1:ℕ):ℝ)-ℓ)^2)*F r) := by
  let q := fun r => ENNReal.ofReal (R41_poisson a ℓ t r)
  let μ := incrementLaw a
  let d := fun r => (actionP a/8)*R41_referenceDensity a (t+1) r*
      (r/((t+1:ℕ):ℝ)-ℓ)^2
  have hq : Measurable q := (R41_poisson_measurable a ℓ t).ennreal_ofReal
  have he (r : ℝ) : ENNReal.ofReal (R41_poisson a ℓ (t+1) r) =
      (∫⁻ z, q (r-z) ∂μ)+ENNReal.ofReal (d r) := by
    change ENNReal.ofReal ((∫ z, R41_poisson a ℓ t (r-z) ∂μ)+d r) = _
    have hp (z : ℝ) := (R41_poisson_bounds ha ℓ t (r-z)).1
    have hf := (R41_referenceDensity_bounds ha (t+1) r).1
    have hβ := (actionP_pos a).le
    have hd : 0 ≤ d r := by dsimp [d]; positivity
    rw [ENNReal.ofReal_add (integral_nonneg hp) hd,
      ofReal_integral_eq_lintegral_ofReal (R41_poisson_predecessor_integrable ha ℓ t r)
        (Filter.Eventually.of_forall hp)]
  have hR : Measurable (fun p : ℝ×ℝ => q (p.1-p.2)) := by fun_prop
  have hm : Measurable (fun r => (∫⁻ z, q (r-z) ∂μ)*F r) :=
    (hR.lintegral_prod_right' (ν := μ)).mul hF
  unfold R36_poissonTest
  simp_rw [he, add_mul]
  rw [lintegral_add_left hm, R36_convolution_lintegral_test μ hq hF]

theorem R36_reference_iid_law (a : ℝ) (t : ℕ) :
    (R36_iid a (t+1)).map R36_total =
      volume.withDensity (fun r => ENNReal.ofReal (R41_referenceDensity a (t+1) r)) := by
  cases t with
  | zero =>
    have hM := (measurePreserving_funUnique (incrementLaw a) (Fin 1)).map_eq
    have he : (R36_iid a 1).map R36_total = incrementLaw a := by
      change (Measure.pi (fun _ : Fin 1 => incrementLaw a)).map (fun z => ∑ i, z i) = _
      change (Measure.pi (fun _ : Fin 1 => incrementLaw a)).map
        (fun z => z default) = incrementLaw a at hM
      have hfun : (fun z : Fin 1 → ℝ => ∑ i, z i) = (fun z => z default) := by
        funext z
        rw [Fin.sum_univ_one]
        congr 1
      rw [hfun]
      exact hM
    rw [he, R36_incrementLaw_density]
    congr 1
    funext r
    let p := actionP a
    let E := fun x : ℝ => if 0 ≤ x then Real.exp (-x) else 0
    have hp : 0 ≤ p := (actionP_pos a).le
    have hq : 0 ≤ 1-p := sub_nonneg.mpr (actionP_le_one a)
    have hE (x : ℝ) : 0 ≤ E x := by unfold E; split <;> positivity
    have hI (x : ℝ) : intGammaDensity 0 x = ENNReal.ofReal (E x) := by
      rw [intGammaDensity_eq]
      norm_num
      rw [exp_one_density]
      unfold E
      split <;> simp_all
    change ENNReal.ofReal (1-p)*intGammaDensity 0 r +
      ENNReal.ofReal p*intGammaDensity 0 (r-a) =
      ENNReal.ofReal ((1-p)*E r+p*E (r-a))
    rw [hI, hI, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul hp,
      ← ENNReal.ofReal_add (mul_nonneg hq (hE _)) (mul_nonneg hp (hE _))]
  | succ t =>
    rw [R36_tail_sum_gamma, R36_gamma_binomial_as_density a (Nat.succ_pos t)]
    congr 1
    funext r
    rw [R41_referenceDensity, R36_referenceDensity_eq_finite a (Nat.succ_pos t)]

theorem R36_poisson_test_step_iid {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    R36_poissonTest a ℓ (t+1) F =
      (∫⁻ z, R36_poissonTest a ℓ t (fun r => F (z+r)) ∂incrementLaw a) +
      (∫⁻ z, ENNReal.ofReal ((actionP a/8)*
        (R36_total z/((t+1:ℕ):ℝ)-ℓ)^2)*F (R36_total z) ∂R36_iid a (t+1)) := by
  rw [R36_poisson_test_step ha ℓ t hF]
  congr 1
  let G := fun r : ℝ => ENNReal.ofReal ((actionP a/8)*(r/((t+1:ℕ):ℝ)-ℓ)^2)*F r
  have hG : Measurable G := by unfold G; fun_prop
  have hS : Measurable (R36_total : (Fin (t+1) → ℝ) → ℝ) := by unfold R36_total; fun_prop
  have hf : Measurable (fun r => ENNReal.ofReal (R41_referenceDensity a (t+1) r)) :=
    (R41_referenceDensity_measurable a (t+1)).ennreal_ofReal
  change _ = ∫⁻ z, G (R36_total z) ∂R36_iid a (t+1)
  rw [← lintegral_map hG hS, R36_reference_iid_law, lintegral_withDensity_eq_lintegral_mul _ hf hG]
  apply lintegral_congr
  intro r
  have hβ := (actionP_pos a).le
  have hd := (R41_referenceDensity_bounds ha (t+1) r).1
  change ENNReal.ofReal ((actionP a/8)*R41_referenceDensity a (t+1) r*
    (r/((t+1:ℕ):ℝ)-ℓ)^2)*F r =
    ENNReal.ofReal (R41_referenceDensity a (t+1) r)*
      (ENNReal.ofReal ((actionP a/8)*(r/((t+1:ℕ):ℝ)-ℓ)^2)*F r)
  rw [show (actionP a/8)*R41_referenceDensity a (t+1) r*(r/((t+1:ℕ):ℝ)-ℓ)^2 =
    R41_referenceDensity a (t+1) r*((actionP a/8)*(r/((t+1:ℕ):ℝ)-ℓ)^2) by ring,
    ENNReal.ofReal_mul hd, mul_assoc]

def R36_suffixSet : (t : ℕ) → ℕ → Finset (Fin t)
  | 0, _ => ∅
  | t+1, i => if i=t then Finset.univ else (R36_suffixSet t i).map (Fin.succEmb t)

theorem R36_suffixSet_card {t i : ℕ} (hi : i<t) :
    (R36_suffixSet t i).card = i+1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : i=t
    · subst i
      simp [R36_suffixSet]
    · simpa [R36_suffixSet,h] using ih (by omega)

theorem R36_suffixSet_sum_cons {t i : ℕ} (hi : i<t) (y : ℝ) (z : Fin t → ℝ) :
    ∑ k ∈ R36_suffixSet (t+1) i, Fin.cons y z k =
      ∑ k ∈ R36_suffixSet t i, z k := by
  rw [R36_suffixSet, ite_eq_right (by omega), Finset.sum_map]
  exact Finset.sum_congr rfl (fun k _ => by simp)

noncomputable def R36_suffixPay (a ℓ : ℝ) {t : ℕ} (i : ℕ) (z : Fin t → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((actionP a/8)*((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2)

theorem R36_suffixPay_measurable (a ℓ : ℝ) (t i : ℕ) :
    Measurable (R36_suffixPay a ℓ (t := t) i) := by
  unfold R36_suffixPay
  fun_prop

theorem R36_suffixPay_cons {t i : ℕ} (hi : i<t) (a ℓ y : ℝ) (z : Fin t → ℝ) :
    R36_suffixPay a ℓ i (Fin.cons y z) = R36_suffixPay a ℓ i z := by
  unfold R36_suffixPay
  rw [R36_suffixSet_sum_cons hi]

theorem R36_suffixPay_last (a ℓ : ℝ) (t : ℕ) (z : Fin (t+1) → ℝ) :
    R36_suffixPay a ℓ t z =
      ENNReal.ofReal ((actionP a/8)*(R36_total z/((t+1:ℕ):ℝ)-ℓ)^2) := by
  simp [R36_suffixPay,R36_suffixSet,R36_total,Nat.cast_succ]

/-- Unroll the actual R41 Poisson recurrence exactly on the finite iid
reference product. The suffix choice makes the induction's new move first;
exchangeability handles its reversal relative to a prefix. -/
theorem R36_poisson_test_unroll {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    R36_poissonTest a ℓ t F =
      ∑ i ∈ Finset.range t, ∫⁻ z, R36_suffixPay a ℓ i z*F (R36_total z) ∂R36_iid a t := by
  induction t generalizing F with
  | zero => simp [R36_poissonTest,R41_poisson]
  | succ t ih =>
    let μ := incrementLaw a
    let M := R36_iid a t
    let T := R36_iid a (t+1)
    have : IsProbabilityMeasure M := by unfold M R36_iid; infer_instance
    let W := fun i (y : ℝ) (z : Fin t → ℝ) => R36_suffixPay a ℓ i z*F (y+R36_total z)
    have hm (i : ℕ) : Measurable (fun p : ℝ × (Fin t → ℝ) => W i p.1 p.2) := by
      have := R36_suffixPay_measurable a ℓ t i
      change Measurable (fun p : ℝ × (Fin t → ℝ) =>
        R36_suffixPay a ℓ i p.2*F (p.1+R36_total p.2))
      unfold R36_total
      fun_prop
    have hS (y : ℝ) : Measurable (fun r => F (y+r)) := by fun_prop
    rw [R36_poisson_test_step_iid ha ℓ t hF, Finset.sum_range_succ]
    have hL (z : Fin (t+1) → ℝ) := R36_suffixPay_last a ℓ t z
    simp_rw [hL]
    congr 1
    change (∫⁻ y, R36_poissonTest a ℓ t (fun r => F (y+r)) ∂μ) =
      ∑ i ∈ Finset.range t, ∫⁻ z, R36_suffixPay a ℓ i z*F (R36_total z) ∂T
    calc
      _ = ∫⁻ y, ∑ i ∈ Finset.range t, (∫⁻ z, W i y z ∂M) ∂μ := by
        apply lintegral_congr
        intro y
        exact ih (hS y)
      _ = ∑ i ∈ Finset.range t, ∫⁻ y, ∫⁻ z, W i y z ∂M ∂μ :=
        lintegral_finsetSum _ (fun i _ => (hm i).lintegral_prod_right' (ν:=M))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hF' : Measurable (fun z : Fin (t+1) → ℝ =>
          R36_suffixPay a ℓ i z*F (R36_total z)) := by
          have := R36_suffixPay_measurable a ℓ (t+1) i
          unfold R36_total
          fun_prop
        unfold T
        rw [R36_iid_cons_test a t hF']
        apply lintegral_congr
        intro y
        apply lintegral_congr
        intro z
        change _ = R36_suffixPay a ℓ i (Fin.cons y z)*F (R36_total (Fin.cons y z))
        rw [R36_suffixPay_cons (Finset.mem_range.mp hi)]
        simp [W,R36_total,Fin.sum_cons]

#print axioms R36_poisson_test_unroll
#print axioms R36_suffixSet_card
#print axioms R36_suffixPay_cons
#print axioms R36_reference_iid_law
#print axioms R36_poisson_test_step_iid
#print axioms R36_convolution_lintegral_test
#print axioms R36_poisson_test_step
end StrongMaximalEndpoint
