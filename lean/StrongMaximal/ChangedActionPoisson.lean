import StrongMaximal.ChangedActionDensitySemigroup

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_increment_nonneg_ae {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ z ∂incrementLaw a, 0 ≤ z := by
  have h := incrementLaw_Ici a 0 le_rfl
  rw [zero_sub, max_eq_left (neg_nonpos.mpr ha)] at h
  simp only [neg_zero, Real.exp_zero, mul_one, zero_sub, sub_add_cancel, ENNReal.ofReal_one] at h
  change incrementLaw a (Ici 0) = 1 at h
  exact (ae_iff.mpr (by
    change incrementLaw a (Ici 0)ᶜ = 0
    rw [measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, h, tsub_self]))

theorem R41_bernoulliSum_nonneg_ae {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    ∀ᵐ b ∂tiltedBernoulliSumRateOne a 0 t, 0 ≤ b := by
  have hsingle : ∀ᵐ b ∂tiltedBernoulliRateOne a 0, 0 ≤ b := by
    apply ae_iff.mpr
    have h0 : (0:ℝ) ∉ {b : ℝ | ¬ 0 ≤ b} := by simp
    have h1 : (1-(0:ℝ))*a ∉ {b : ℝ | ¬ 0 ≤ b} := by simpa using ha
    simp [tiltedBernoulliRateOne, ha]
  unfold tiltedBernoulliSumRateOne
  rw [ae_map_iff (by fun_prop : Measurable (fun z : Fin t → ℝ => ∑ i, z i)).aemeasurable
    measurableSet_Ici]
  have hprod : ∀ᵐ z : Fin t → ℝ ∂Measure.pi (fun _ => tiltedBernoulliRateOne a 0),
      ∀ i, 0 ≤ z i :=
    eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae (i:=i)).eventually hsingle
  exact hprod.mono (fun _ hz => Finset.sum_nonneg (fun i _ => hz i))

theorem R41_physicalDensity_negative {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k)
    {r : ℝ} (hr : r < 0) : R41_physicalDensity a 0 k r = 0 := by
  rw [R41_physicalDensity_zero_eq_gamma]
  unfold gammaConvolvedDensity
  calc
    _ = ∫ _ : ℝ, (0:ℝ) ∂tiltedBernoulliSumRateOne a 0 (k+1) := by
      apply integral_congr_ae
      filter_upwards [R41_bernoulliSum_nonneg_ae ha (k+1)] with z hz
      have he : r-z ≤ 0 := by linarith
      simp [positiveGammaDensity, max_eq_right he, zero_pow hk.ne']
    _ = 0 := integral_zero _ _

/-- The explicit one-step density uses the exponential's support indicator,
avoiding the 0^0 convention of the continuous integer-gamma formula. -/
noncomputable def R41_referenceDensity (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun r =>
      (1-actionP a)*(if 0 ≤ r then Real.exp (-r) else 0) +
      actionP a*(if 0 ≤ r-a then Real.exp (-(r-a)) else 0)
  | k+2 => R41_physicalDensity a 0 (k+1)

theorem R41_referenceDensity_measurable (a : ℝ) (t : ℕ) :
    Measurable (R41_referenceDensity a t) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
    cases t with
    | zero =>
      change Measurable (fun r : ℝ =>
        (1-actionP a)*(if 0 ≤ r then Real.exp (-r) else 0) +
        actionP a*(if 0 ≤ r-a then Real.exp (-(r-a)) else 0))
      have he : Measurable (fun r : ℝ => if 0 ≤ r then Real.exp (-r) else 0) :=
        Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
      exact (measurable_const.mul he).add
        (measurable_const.mul (he.comp (measurable_id.sub_const a)))
    | succ t => exact (R41_physicalDensity_continuous a 0 (Nat.succ_pos t)).measurable

theorem R41_referenceDensity_bounds {a : ℝ} (ha : 0 ≤ a) (t : ℕ) (r : ℝ) :
    0 ≤ R41_referenceDensity a t r ∧ R41_referenceDensity a t r ≤ 1 ∧
    (r < 0 → R41_referenceDensity a t r = 0) := by
  cases t with
  | zero => simp [R41_referenceDensity]
  | succ t =>
    cases t with
    | zero =>
      let e := fun x : ℝ => if 0 ≤ x then Real.exp (-x) else 0
      have he (x : ℝ) : 0 ≤ e x ∧ e x ≤ 1 := by
        unfold e
        split_ifs with hx
        · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
        · norm_num
      have hp : 0 ≤ actionP a := (actionP_pos a).le
      have hq : 0 ≤ 1-actionP a := sub_nonneg.mpr (actionP_le_one a)
      change 0 ≤ (1-actionP a)*e r+actionP a*e (r-a) ∧
        (1-actionP a)*e r+actionP a*e (r-a) ≤ 1 ∧
        (r < 0 → (1-actionP a)*e r+actionP a*e (r-a) = 0)
      refine ⟨add_nonneg (mul_nonneg hq (he r).1) (mul_nonneg hp (he _).1), ?_, ?_⟩
      · calc
          _ ≤ (1-actionP a)*1+actionP a*1 :=
            add_le_add (mul_le_mul_of_nonneg_left (he r).2 hq)
              (mul_le_mul_of_nonneg_left (he _).2 hp)
          _ = 1 := by ring
      · intro hr
        have hn : r-a < 0 := by linarith
        simp [e, hr.not_ge, hn.not_ge]
    | succ t =>
      exact ⟨R41_physicalDensity_nonneg a 0 (by norm_num) (t+1) r,
        R41_physicalDensity_le_one a (Nat.succ_pos t) r,
        fun hr => R41_physicalDensity_negative ha (Nat.succ_pos t) hr⟩

theorem R41_referenceDensity_step (a : ℝ) {t : ℕ} (ht : 2 ≤ t) (r : ℝ) :
    R41_referenceDensity a (t+1) r =
      ∫ z, R41_referenceDensity a t (r-z) ∂incrementLaw a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa [Nat.add_comm 2 k, R41_referenceDensity] using
    R41_physicalDensity_step a (k:=k+1) (Nat.succ_pos k) r

noncomputable def R41_poisson (a ℓ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | t+1 => fun r =>
      (∫ z, R41_poisson a ℓ t (r-z) ∂incrementLaw a) +
        (actionP a/8)*R41_referenceDensity a (t+1) r*(r/(↑(t+1):ℝ)-ℓ)^2

theorem R41_poisson_measurable (a ℓ : ℝ) (t : ℕ) : Measurable (R41_poisson a ℓ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hm : Measurable (fun p : ℝ×ℝ => R41_poisson a ℓ t (p.1-p.2)) :=
      ih.comp (measurable_fst.sub measurable_snd)
    have h1 := hm.stronglyMeasurable.integral_prod_right' (ν:=incrementLaw a)
    exact h1.measurable.add ((measurable_const.mul (R41_referenceDensity_measurable a _)).mul
      (by fun_prop))

theorem R41_poisson_bounds {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ) (r : ℝ) :
    0 ≤ R41_poisson a ℓ t r ∧
    R41_poisson a ℓ t r ≤ (actionP a/8)*(t:ℝ)*(max r 0+|ℓ|)^2 ∧
    (r < 0 → R41_poisson a ℓ t r = 0) := by
  have hβ : 0 ≤ actionP a/8 := by positivity [(actionP_pos a).le]
  induction t generalizing r with
  | zero => simp [R41_poisson]
  | succ t ih =>
    let B : ℝ := (max r 0+|ℓ|)^2
    let C : ℝ := (actionP a/8)*(t:ℝ)*B
    let h := fun z => R41_poisson a ℓ t (r-z)
    have hmeas : Measurable h :=
      (R41_poisson_measurable a ℓ t).comp (measurable_const.sub measurable_id)
    have hb : ∀ᵐ z ∂incrementLaw a, ‖h z‖ ≤ C := by
      filter_upwards [R41_increment_nonneg_ae ha] with z hz
      rw [Real.norm_of_nonneg (ih (r-z)).1]
      apply (ih (r-z)).2.1.trans
      have hm : max (r-z) 0 ≤ max r 0 := max_le_max_right 0 (sub_le_self r hz)
      have hbefore : 0 ≤ max (r-z) 0+|ℓ| :=
        add_nonneg (le_max_right _ _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbefore
        (add_le_add_left hm |ℓ|) 2) (by positivity)
    have hi : Integrable h (incrementLaw a) := Integrable.of_bound hmeas.aestronglyMeasurable C hb
    have hC : (∫ z, h z ∂incrementLaw a) ≤ C := by
      have hep : h ≤ᵐ[incrementLaw a] fun _ => C := by
        filter_upwards [hb] with z hz
        exact (le_abs_self (h z)).trans (by simpa [Real.norm_eq_abs] using hz)
      exact (integral_mono_ae hi (integrable_const _) hep).trans_eq (by simp)
    let d := R41_referenceDensity a (t+1) r
    obtain ⟨hd0, hd1, hdz⟩ := R41_referenceDensity_bounds ha (t+1) r
    let δ : ℝ := r/(↑(t+1):ℝ)-ℓ
    change 0 ≤ (∫ z, h z ∂incrementLaw a) + (actionP a/8)*d*δ^2 ∧
      (∫ z, h z ∂incrementLaw a) + (actionP a/8)*d*δ^2 ≤
        (actionP a/8)*(↑(t+1):ℝ)*B ∧
      (r < 0 → (∫ z, h z ∂incrementLaw a) + (actionP a/8)*d*δ^2 = 0)
    have hsmall : d*δ^2 ≤ B := by
      by_cases hr : r < 0
      · have hz : d = 0 := hdz hr
        rw [hz, zero_mul]
        positivity
      · have hr0 : 0 ≤ r := le_of_not_gt hr
        have hT : (1:ℝ) ≤ (↑(t+1):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le t))
        have hdiv : r/(↑(t+1):ℝ) ≤ r := div_le_self hr0 hT
        have hδ : |δ| ≤ max r 0+|ℓ| := by
          unfold δ
          rw [max_eq_left hr0]
          have hAbs : |r/(↑(t+1):ℝ)| ≤ r := by
            rw [abs_of_nonneg (div_nonneg hr0 (by positivity))]
            exact hdiv
          exact (abs_sub _ _).trans (add_le_add_left hAbs _)
        have hsq : δ^2 ≤ B := by
          rw [← sq_abs δ]
          exact pow_le_pow_left₀ (abs_nonneg _) hδ _
        exact (mul_le_mul_of_nonneg_right hd1 (sq_nonneg δ)).trans (by simpa using hsq)
    refine ⟨add_nonneg (integral_nonneg fun z => (ih (r-z)).1)
      (mul_nonneg (mul_nonneg hβ hd0) (sq_nonneg δ)), ?_, ?_⟩
    · have hsum := add_le_add hC (mul_le_mul_of_nonneg_left hsmall hβ)
      rw [← mul_assoc] at hsum
      refine hsum.trans_eq ?_
      unfold C
      push_cast
      ring
    · intro hr
      have hz : (∫ z, h z ∂incrementLaw a) = 0 := by
        calc
          _ = ∫ _ : ℝ, (0:ℝ) ∂incrementLaw a := by
            apply integral_congr_ae
            filter_upwards [R41_increment_nonneg_ae ha] with z hz
            exact (ih (r-z)).2.2 (by linarith)
          _ = 0 := integral_zero _ _
      simp [hz, show d = 0 from hdz hr]

theorem R41_poisson_predecessor_integrable {a : ℝ} (ha : 0 ≤ a)
    (ℓ : ℝ) (t : ℕ) (r : ℝ) :
    Integrable (fun z => R41_poisson a ℓ t (r-z)) (incrementLaw a) := by
  apply Integrable.of_bound
    ((R41_poisson_measurable a ℓ t).comp
      (measurable_const.sub (measurable_id : Measurable (id : ℝ → ℝ)))).aestronglyMeasurable
    ((actionP a/8)*(t:ℝ)*(max r 0+|ℓ|)^2)
  filter_upwards [R41_increment_nonneg_ae ha] with z hz
  obtain ⟨hn, hu, _⟩ := R41_poisson_bounds ha ℓ t (r-z)
  change ‖R41_poisson a ℓ t (r-z)‖ ≤ _
  rw [Real.norm_of_nonneg hn]
  apply hu.trans
  have hm := max_le_max_right (0:ℝ) (sub_le_self r hz)
  have hB : 0 ≤ max (r-z) 0+|ℓ| := add_nonneg (le_max_right _ _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (add_le_add_left hm |ℓ|) 2)
    (by positivity [(actionP_pos a).le])

theorem R41_referenceDensity_predecessor_integrable {a : ℝ}
    (ha : 0 ≤ a) (t : ℕ) (r : ℝ) :
    Integrable (fun z => R41_referenceDensity a t (r-z)) (incrementLaw a) := by
  apply Integrable.of_bound
    ((R41_referenceDensity_measurable a t).comp
      (measurable_const.sub (measurable_id : Measurable (id : ℝ → ℝ)))).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro z
  obtain ⟨hn, hu, _⟩ := R41_referenceDensity_bounds ha t (r-z)
  change ‖R41_referenceDensity a t (r-z)‖ ≤ 1
  rwa [Real.norm_of_nonneg hn]

noncomputable def R41_poissonPotential (a ℓ α : ℝ) (s : ℕ → ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  α*R41_poisson a ℓ t r+s t*R41_referenceDensity a t r

noncomputable def R41_poissonSource (a ℓ α : ℝ) (s : ℕ → ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  R41_poissonPotential a ℓ α s (t+1) r -
    ∫ z, R41_poissonPotential a ℓ α s t (r-z) ∂incrementLaw a

theorem R41_poissonSource_lower {a : ℝ} (ha : 0 ≤ a)
    (ℓ α : ℝ) {s : ℕ → ℝ} (hs : Monotone s) {t : ℕ} (ht : 2 ≤ t) (r : ℝ) :
    α*(actionP a/8)*R41_referenceDensity a (t+1) r*(r/(↑(t+1):ℝ)-ℓ)^2 ≤
      R41_poissonSource a ℓ α s t r := by
  exact R41_poisson_source_from_recurrences a r (R41_poisson a ℓ t)
    (R41_referenceDensity a t) (R41_poisson_predecessor_integrable ha ℓ t r)
    (R41_referenceDensity_predecessor_integrable ha t r)
    (show R41_poisson a ℓ (t+1) r = _ from rfl) (R41_referenceDensity_step a ht r)
    (hs (Nat.le_succ t)) (R41_referenceDensity_bounds ha (t+1) r).1

#print axioms R41_poissonSource_lower
#print axioms R41_poisson_bounds
#print axioms R41_referenceDensity_step
#print axioms R41_poisson_measurable
end StrongMaximalEndpoint
