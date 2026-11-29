import StrongMaximal.TiltedWholeLine
import FixedContinuousDensity
import AffineDensity

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def tiltedBernoulliRateOne (a θ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-tiltedActionP a θ) • Measure.dirac (0:ℝ) +
    ENNReal.ofReal (tiltedActionP a θ) • Measure.dirac ((1-θ)*a)

instance tiltedBernoulliRateOne_probability (a θ : ℝ) :
    IsProbabilityMeasure (tiltedBernoulliRateOne a θ) where
  measure_univ := by
    have hp := tiltedActionP_nonneg a θ
    have hq := sub_nonneg.mpr (tiltedActionP_le_one a θ)
    simp only [tiltedBernoulliRateOne, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add hq hp, sub_add_cancel, ENNReal.ofReal_one]

noncomputable def tiltedIncrementRateOne (a θ : ℝ) : Measure ℝ :=
  ((expMeasure 1).prod (tiltedBernoulliRateOne a θ)).map (fun z : ℝ×ℝ => z.1+z.2)

instance tiltedIncrementRateOne_probability (a θ : ℝ) :
    IsProbabilityMeasure (tiltedIncrementRateOne a θ) := by
  letI := isProbabilityMeasure_expMeasure (r:=1) zero_lt_one
  unfold tiltedIncrementRateOne
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : ℝ×ℝ => z.1+z.2) by fun_prop).aemeasurable).2 inferInstance

theorem expRateOne_map_to_rate {r : ℝ} (hr : 0 < r) :
    (expMeasure 1).map (fun x : ℝ => r⁻¹*x) = expMeasure r := by
  letI := isProbabilityMeasure_expMeasure hr
  letI := isProbabilityMeasure_expMeasure (r:=1) zero_lt_one
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_mul, exp_one_charFun, exp_rate_charFun hr]
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  have he : (1-(r:ℂ)⁻¹*(u:ℂ)*Complex.I)*(r:ℂ) = (r:ℂ)-(u:ℂ)*Complex.I := by
    field_simp [hr0]
  rw [← he]
  have hd : (1-(r:ℂ)⁻¹*(u:ℂ)*Complex.I) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [Complex.mul_re, Complex.mul_im, Complex.inv_im] at hh
  field_simp [hr0,hd]

/-- Literal posterior law is a dilation of the rate-one independent
exponential plus posterior-scaled Bernoulli law. -/
theorem tiltedIncrement_eq_mapRateOne (a θ : ℝ) (hθ : θ < 1) :
    tiltedIncrement a θ =
      (tiltedIncrementRateOne a θ).map (fun x : ℝ => (1-θ)⁻¹*x) := by
  rw [tiltedIncrement_mixture a θ hθ]
  let r := 1-θ
  have hr : 0 < r := sub_pos.mpr hθ
  let h : ℝ×ℝ → ℝ := fun z => z.1+z.2
  let S : ℝ → ℝ := fun x => r⁻¹*x
  have hm : Measurable h := measurable_fst.add measurable_snd
  have hs : Measurable S := measurable_const.mul measurable_id
  unfold tiltedIncrementRateOne
  change _ = (((expMeasure 1).prod (tiltedBernoulliRateOne a θ)).map h).map S
  rw [Measure.map_map hs hm,
    show S ∘ h = h ∘ Prod.map S S by
      funext z; unfold S h Function.comp; simp; ring,
    ← Measure.map_map hm (hs.prodMap hs), ← Measure.map_prod_map _ _ hs hs,
    expRateOne_map_to_rate hr]
  have he : (tiltedBernoulliRateOne a θ).map S =
      ENNReal.ofReal (1-tiltedActionP a θ) • Measure.dirac (0:ℝ) +
        ENNReal.ofReal (tiltedActionP a θ) • Measure.dirac a := by
    unfold tiltedBernoulliRateOne
    rw [Measure.map_add _ _ hs, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hs, Measure.map_dirac' hs]
    unfold S
    rw [mul_zero,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    all_goals exact hs.aemeasurable
  rw [he]
  letI := isProbabilityMeasure_expMeasure hr
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hm ht, Measure.prod_apply_symm (ht.preimage hm)]
  change _ = ∫⁻ y, expMeasure r ((fun x : ℝ => x+y) ⁻¹' t)
    ∂(ENNReal.ofReal (1-tiltedActionP a θ) • Measure.dirac (0:ℝ) +
        ENNReal.ofReal (tiltedActionP a θ) • Measure.dirac a)
  have hf : Measurable (fun y => expMeasure r ((fun x : ℝ => x+y) ⁻¹' t)) :=
    measurable_measure_prodMk_right (ht.preimage hm)
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac' _ hf,lintegral_dirac' _ hf,add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,Measure.map_apply (by fun_prop) ht]
  simp [r]

#print axioms expRateOne_map_to_rate
#print axioms tiltedIncrement_eq_mapRateOne
noncomputable def tiltedBernoulliSumRateOne (a θ : ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => tiltedBernoulliRateOne a θ)).map
    (fun z : Fin n → ℝ => ∑ i, z i)

instance tiltedBernoulliSumRateOne_probability (a θ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (tiltedBernoulliSumRateOne a θ n) := by
  unfold tiltedBernoulliSumRateOne
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : Fin n → ℝ => ∑ i, z i) by fun_prop).aemeasurable).2 inferInstance

noncomputable def tiltedRateOneSum (a θ : ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => tiltedIncrementRateOne a θ)).map
    (fun z : Fin n → ℝ => ∑ i, z i)

/-- True fixed witness law is the sum of an independent integer-shape Gamma
and the sum of its scaled Bernoulli moves; no distributional approximation. -/
theorem tiltedRateOne_sum_gamma_bernoulli (n : ℕ) (a θ : ℝ) :
    tiltedRateOneSum a θ (n+1) =
      ((gammaMeasure ((n:ℝ)+1) 1).prod (tiltedBernoulliSumRateOne a θ (n+1))).map
        (fun z : ℝ × ℝ => z.1+z.2) := by
  let I := Fin (n+1)
  let E : I → Measure ℝ := fun _ => expMeasure 1
  let B : I → Measure ℝ := fun _ => tiltedBernoulliRateOne a θ
  let h : ℝ × ℝ → ℝ := fun z => z.1+z.2
  let s : (I → ℝ) → ℝ := fun z => ∑ i, z i
  let F := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  let pm := Measure.pi (fun i : I => (E i).prod (B i))
  have hE (i : I) : IsProbabilityMeasure (E i) := isProbabilityMeasure_expMeasure zero_lt_one
  have hB (i : I) : IsProbabilityMeasure (B i) := tiltedBernoulliRateOne_probability _ _
  have hh : Measurable h := measurable_fst.add measurable_snd
  have hs : Measurable s := by unfold s; fun_prop
  have hc : Measurable (fun z : I → ℝ × ℝ => fun i : I => h (z i)) := by
    exact Measurable.of_eval (fun i => hh.comp (measurable_pi_apply i))
  have hm (i : I) : SigmaFinite (((E i).prod (B i)).map h) := by
    rw [show ((E i).prod (B i)).map h = tiltedIncrementRateOne a θ from rfl]
    infer_instance
  have hp := Measure.pi_map_pi (μ := fun i : I => (E i).prod (B i)) (f := fun _ => h)
    (hμ:=hm) (fun _ => hh.aemeasurable)
  have hleft : pm.map (fun z : I → ℝ × ℝ => fun i : I => h (z i)) =
      Measure.pi (fun i : I => tiltedIncrementRateOne a θ) := by
    simpa only [pm, show ∀ i : I, ((E i).prod (B i)).map h = tiltedIncrementRateOne a θ
      from fun i => rfl] using hp
  have sigE : ∀ i : I, SigmaFinite (E i) := fun i => by have := hE i; infer_instance
  have sigB : ∀ i : I, SigmaFinite (B i) := fun i => by have := hB i; infer_instance
  have he := (@measurePreserving_arrowProdEquivProdArrow ℝ ℝ I _ _ _ E B sigE sigB).map_eq
  have hfun : s ∘ (fun z : I → ℝ × ℝ => fun i : I => h (z i)) =
      h ∘ (Prod.map s s) ∘ F := by
    funext z
    change (∑ i, ((z i).1 + (z i).2)) = (∑ i, (z i).1) + (∑ i, (z i).2)
    exact Finset.sum_add_distrib
  unfold tiltedRateOneSum
  change (Measure.pi (fun i : I => tiltedIncrementRateOne a θ)).map s = _
  rw [← hleft, Measure.map_map hs hc, hfun, ← Measure.map_map hh ((hs.prodMap hs).comp F.measurable),
    ← Measure.map_map (hs.prodMap hs) F.measurable]
  change ((pm.map F).map (Prod.map s s)).map h = _
  rw [show pm.map F = (Measure.pi E).prod (Measure.pi B) from he]
  rw [← Measure.map_prod_map (Measure.pi E) (Measure.pi B) hs hs]
  change (((Measure.pi E).map s).prod ((Measure.pi B).map s)).map h = _
  rw [show (Measure.pi E).map s = gammaMeasure ((n:ℝ)+1) 1 from sum_exp_gamma n]

  rfl

#print axioms tiltedRateOne_sum_gamma_bernoulli

noncomputable def tiltedScaleRateOne (a θ : ℝ) (n : ℕ) : ℝ :=
  (1-θ)*tiltedStandardDeviation a θ n

noncomputable def tiltedCenterRateOne (a θ : ℝ) (n : ℕ) : ℝ :=
  (1-θ)*(n:ℝ)*saddleMean a θ

theorem standardizedTiltedSum_eq_rateOne_affine (a θ : ℝ) {n : ℕ} (hn : 0 < n)
    (hθ : θ < 1) :
    standardizedTiltedSum a θ n =
      ((tiltedRateOneSum a θ n).map (fun x => x-tiltedCenterRateOne a θ n)).map
        (fun x => (tiltedScaleRateOne a θ n)⁻¹*x) := by
  let r := 1-θ
  let s := tiltedStandardDeviation a θ n
  let y := saddleMean a θ
  let S := fun z : Fin n → ℝ => ∑ i, z i
  let h := fun x : ℝ => r⁻¹*x
  have hr : 0 < r := sub_pos.mpr hθ
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ
  have hh : Measurable h := measurable_const.mul measurable_id
  have hS : Measurable S := by unfold S; fun_prop
  have hg : Measurable (fun z : Fin n → ℝ => fun i => h (z i)) :=
    Measurable.of_eval (fun i => hh.comp (measurable_pi_apply i))
  have hp := Measure.pi_map_pi (μ := fun _ : Fin n => tiltedIncrementRateOne a θ)
    (f := fun _ => h) (fun _ => hh.aemeasurable)
  have hre : Measure.pi (fun _ : Fin n => tiltedIncrement a θ) =
      (Measure.pi (fun _ : Fin n => tiltedIncrementRateOne a θ)).map
        (fun z => fun i => h (z i)) := by
    simpa only [tiltedIncrement_eq_mapRateOne a θ hθ] using hp.symm
  let f := fun z : Fin n → ℝ => S z-(n:ℝ)*y
  let f₁ := fun x : ℝ => s⁻¹*x
  let f₂ := fun x : ℝ => x-r*(n:ℝ)*y
  let f₃ := fun x : ℝ => (r*s)⁻¹*x
  have hf : Measurable f := hS.sub_const _
  have hf₁ : Measurable f₁ := measurable_const.mul measurable_id
  have hf₂ : Measurable f₂ := measurable_id.sub_const _
  have hf₃ : Measurable f₃ := measurable_const.mul measurable_id
  unfold standardizedTiltedSum centeredTiltedSum tiltedRateOneSum
  rw [hre]
  change (((Measure.pi (fun _ : Fin n => tiltedIncrementRateOne a θ)).map
    (fun z => fun i => h (z i))).map f).map f₁ =
    (((Measure.pi (fun _ : Fin n => tiltedIncrementRateOne a θ)).map S).map f₂).map f₃
  rw [Measure.map_map hf₁ hf, Measure.map_map (hf₁.comp hf) hg,
    Measure.map_map hf₃ hf₂, Measure.map_map (hf₃.comp hf₂) hS]
  congr 1
  funext z
  unfold Function.comp
  change s⁻¹*((∑ i : Fin n, r⁻¹*z i)-(n:ℝ)*y) =
    (r*s)⁻¹*(S z-r*(n:ℝ)*y)
  rw [← Finset.mul_sum]
  unfold S
  field_simp [hr.ne',hs.ne'] <;> ring

noncomputable def actualTiltedStandardizedDensity (a θ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let s := tiltedScaleRateOne a θ (k+1)
  s*gammaConvolvedDensity k (tiltedBernoulliSumRateOne a θ (k+1))
    (s*x+tiltedCenterRateOne a θ (k+1))

theorem actualTiltedStandardizedDensity_continuous (a θ : ℝ) {k : ℕ} (hk : 0 < k) :
    Continuous (actualTiltedStandardizedDensity a θ k) := by
  unfold actualTiltedStandardizedDensity
  exact continuous_const.mul ((continuous_gammaConvolvedDensity _ hk _).comp (by fun_prop))

theorem actualTiltedStandardizedDensity_nonneg (a θ : ℝ) (k : ℕ) (hθ : θ < 1) (x : ℝ) :
    0 ≤ actualTiltedStandardizedDensity a θ k x := by
  unfold actualTiltedStandardizedDensity tiltedScaleRateOne
  exact mul_nonneg (mul_nonneg (sub_pos.mpr hθ).le
    (tiltedStandardDeviation_pos a θ (by omega) hθ).le) (gammaConvolvedDensity_nonneg _ _ _)

/-- Exact continuous density for the actual standardized tilted measure,
valid for integer n=k+1≥2. -/
theorem standardizedTiltedSum_actual_density (a θ : ℝ) {k : ℕ} (hk : 0 < k) (hθ : θ < 1) :
    standardizedTiltedSum a θ (k+1) =
      (volume : Measure ℝ).withDensity (fun x =>
        ENNReal.ofReal (actualTiltedStandardizedDensity a θ k x)) := by
  let s := tiltedScaleRateOne a θ (k+1)
  let c := tiltedCenterRateOne a θ (k+1)
  let q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (gammaConvolvedDensity k (tiltedBernoulliSumRateOne a θ (k+1)) x)
  have hs : 0 < s := mul_pos (sub_pos.mpr hθ)
    (tiltedStandardDeviation_pos a θ (by omega) hθ)
  have hq : Measurable q := (continuous_gammaConvolvedDensity _ hk _).measurable.ennreal_ofReal
  rw [standardizedTiltedSum_eq_rateOne_affine a θ (by omega) hθ,
    tiltedRateOne_sum_gamma_bernoulli k a θ, sum_gamma_withDensity k hk]
  change (((volume:Measure ℝ).withDensity q).map (fun x => x-c)).map (fun x => s⁻¹*x) = _
  rw [show (fun x => x-c) = (fun x => x+(-c)) by ext x; ring,
    map_add_withDensity q hq (-c)]
  have hq' : Measurable (fun x => q (x-(-c))) := hq.comp (measurable_id.sub_const _)
  rw [map_scale_withDensity _ hq' hs]
  congr 1
  funext x
  rw [sub_neg_eq_add]
  unfold actualTiltedStandardizedDensity q
  rw [ENNReal.ofReal_mul hs.le]

#print axioms standardizedTiltedSum_eq_rateOne_affine
#print axioms standardizedTiltedSum_actual_density
#print axioms actualTiltedStandardizedDensity_continuous
end StrongMaximalEndpoint
