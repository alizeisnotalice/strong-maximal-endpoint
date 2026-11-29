import StrongMaximal.ChangedActionPoissonHarmonic

open MeasureTheory
open scoped ENNReal BigOperators
namespace StrongMaximalEndpoint

noncomputable def R36_binWeightE (n : ℕ) (p q : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (n.choose k : ℝ≥0∞)*p^k*q^(n-k)

theorem R36_binWeightE_pascal {n k : ℕ} (hk : k < n) (p q : ℝ≥0∞) :
    q*R36_binWeightE n p q (k+1)+p*R36_binWeightE n p q k =
      R36_binWeightE (n+1) p q (k+1) := by
  unfold R36_binWeightE
  rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul]
  rw [show n+1-(k+1)=n-k by omega, show n-k=(n-(k+1))+1 by omega, pow_succ q, pow_succ p]
  rw [add_comm]
  congr 1 <;> ac_rfl

theorem R36_binomial_test_step (n : ℕ) (p q : ℝ≥0∞) (F : ℕ → ℝ≥0∞) :
    q*(∑ k ∈ Finset.range (n+1), R36_binWeightE n p q k*F k) +
      p*(∑ k ∈ Finset.range (n+1), R36_binWeightE n p q k*F (k+1)) =
        ∑ k ∈ Finset.range (n+2), R36_binWeightE (n+1) p q k*F k := by
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' (f:=fun k => q*(R36_binWeightE n p q k*F k)),
    Finset.sum_range_succ (f:=fun k => p*(R36_binWeightE n p q k*F (k+1)))]
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ' (f:=fun k => R36_binWeightE (n+1) p q k*F k)]
  have hzero : q*(R36_binWeightE n p q 0*F 0) = R36_binWeightE (n+1) p q 0*F 0 := by
    simp [R36_binWeightE, pow_succ']; ac_rfl
  have hlast : p*(R36_binWeightE n p q n*F (n+1)) =
      R36_binWeightE (n+1) p q (n+1)*F (n+1) := by
    simp [R36_binWeightE, pow_succ']; ac_rfl
  rw [hzero, hlast]
  rw [show (∑ k ∈ Finset.range n, q*(R36_binWeightE n p q (k+1)*F (k+1))) +
      R36_binWeightE (n+1) p q 0*F 0 +
      ((∑ k ∈ Finset.range n, p*(R36_binWeightE n p q k*F (k+1))) +
        R36_binWeightE (n+1) p q (n+1)*F (n+1)) =
      ((∑ k ∈ Finset.range n, q*(R36_binWeightE n p q (k+1)*F (k+1))) +
       (∑ k ∈ Finset.range n, p*(R36_binWeightE n p q k*F (k+1))) +
        R36_binWeightE (n+1) p q 0*F 0) + R36_binWeightE (n+1) p q (n+1)*F (n+1) by ac_rfl,
     ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [← mul_assoc, ← mul_assoc, ← add_mul, R36_binWeightE_pascal hk']

theorem R36_bernoulli_sum_succ (a θ : ℝ) (n : ℕ) :
    tiltedBernoulliSumRateOne a θ (n+1) =
      ((tiltedBernoulliRateOne a θ).prod (tiltedBernoulliSumRateOne a θ n)).map
        (fun z : ℝ×ℝ => z.1+z.2) := by
  let μ := tiltedBernoulliRateOne a θ
  let I := Fin (n+1)
  let i : I := 0
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : I => ℝ) i
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ => μ)
  let Q : Measure (I → ℝ) := Measure.pi (fun _ => μ)
  let S : (Fin n → ℝ) → ℝ := fun z => ∑ j, z j
  let A : ℝ×(Fin n → ℝ) → ℝ×ℝ := Prod.map id S
  let B : ℝ×ℝ → ℝ := fun z => z.1+z.2
  have hS : Measurable S := by unfold S; fun_prop
  have hA : Measurable A := measurable_id.prodMap hS
  have hB : Measurable B := measurable_fst.add measurable_snd
  have hE : Q.map E = μ.prod P :=
    (measurePreserving_piFinSuccAbove (fun _ : I => μ) i).map_eq
  have hfun : (fun z : I → ℝ => ∑ j,z j) = B ∘ A ∘ E := by
    funext z
    exact Fin.sum_univ_succAbove z i
  change Q.map _ = (μ.prod (P.map S)).map B
  rw [hfun, ← Measure.map_map hB (hA.comp E.measurable), ← Measure.map_map hA E.measurable, hE]
  rw [show (μ.prod P).map A = μ.prod (P.map S) by
    unfold A; rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]]

/-- Exact Bernoulli sum integral of each measurable nonnegative test.
No injection assumption on the spacing, so it includes zero action. -/
theorem R36_bernoulli_sum_test (a θ : ℝ) (n : ℕ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    let p := ENNReal.ofReal (tiltedActionP a θ)
    let q := ENNReal.ofReal (1-tiltedActionP a θ)
    let b := (1-θ)*a
    (∫⁻ x, F x ∂tiltedBernoulliSumRateOne a θ n) =
      ∑ k ∈ Finset.range (n+1), R36_binWeightE n p q k*F (b*k) := by
  let μ := tiltedBernoulliRateOne a θ
  let p := ENNReal.ofReal (tiltedActionP a θ)
  let q := ENNReal.ofReal (1-tiltedActionP a θ)
  let b := (1-θ)*a
  change (∫⁻ x, F x ∂tiltedBernoulliSumRateOne a θ n) =
    ∑ k ∈ Finset.range (n+1), R36_binWeightE n p q k*F (b*k)
  induction n generalizing F with
  | zero =>
    have h0 : tiltedBernoulliSumRateOne a θ 0 = Measure.dirac 0 := by
      unfold tiltedBernoulliSumRateOne
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [h0, lintegral_dirac' _ hF]
    simp [R36_binWeightE]
  | succ n ih =>
    rw [R36_bernoulli_sum_succ]
    let T := tiltedBernoulliSumRateOne a θ n
    have hAdd : Measurable (fun z : ℝ×ℝ => z.1+z.2) := measurable_fst.add measurable_snd
    have hProd : Measurable (fun z : ℝ×ℝ => F (z.1+z.2)) := hF.comp hAdd
    rw [lintegral_map hF hAdd, lintegral_prod _ hProd.aemeasurable]
    have hh : Measurable (fun y : ℝ => ∫⁻ x, F (y+x) ∂T) :=
      Measurable.lintegral_prod_right hProd
    change (∫⁻ y, (∫⁻ x, F (y+x) ∂T) ∂(q • Measure.dirac (0:ℝ)+p • Measure.dirac b)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
      lintegral_dirac' _ hh, lintegral_dirac' _ hh]
    change q*(∫⁻ x, F (0+x) ∂T)+p*(∫⁻ x, F (b+x) ∂T) = _
    simp only [zero_add]
    have hshift : Measurable (fun x => F (b+x)) := hF.comp (measurable_const.add measurable_id)
    unfold T
    rw [ih hF, ih hshift]
    simp_rw [show ∀ k : ℕ, b+b*(k:ℝ)=b*((k+1:ℕ):ℝ) by intro k; push_cast; ring]
    exact R36_binomial_test_step n p q (fun k => F (b*k))

/-- Actual independent Gamma/Bernoulli convolution equals the explicit
finite mixture, pointwise. -/
theorem R36_gammaConvolved_eq_finite (a θ : ℝ) {j : ℕ} (hj : 0 < j) (n : ℕ) (r : ℝ) :
    gammaConvolvedDensity j (tiltedBernoulliSumRateOne a θ n) r =
      R36_mixedDensity j n ((1-θ)*a) (tiltedActionP a θ) r := by
  let μ := tiltedBernoulliSumRateOne a θ n
  let p := tiltedActionP a θ
  let b := (1-θ)*a
  let g := fun x : ℝ => positiveGammaDensity j (r-x)
  let F := fun x : ℝ => ENNReal.ofReal (g x)
  have hg : Continuous g :=
    (continuous_positiveGammaDensity j).comp (continuous_const.sub continuous_id)
  have hF : Measurable F := hg.measurable.ennreal_ofReal
  have hI : Integrable g μ := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro x
    change ‖positiveGammaDensity j (r-x)‖ ≤ 1
    rw [Real.norm_of_nonneg (positiveGammaDensity_nonneg j _)]
    exact positiveGammaDensity_le_one j hj _
  have hEq : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, F x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun x =>
      positiveGammaDensity_nonneg j (r-x))
  have hprob := R36_bernoulli_sum_test a θ n hF
  change (∫⁻ x, F x ∂μ) =
    ∑ k ∈ Finset.range (n+1), R36_binWeightE n (ENNReal.ofReal p) (ENNReal.ofReal (1-p)) k*F (b*k)
      at hprob
  rw [hprob] at hEq
  change (∫ x, g x ∂μ) = _
  have hpos : 0 ≤ ∫ x, g x ∂μ := integral_nonneg (fun x => positiveGammaDensity_nonneg j _)
  have hm := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_ofReal hpos] at hm
  rw [hm, ENNReal.toReal_sum]
  · unfold R36_mixedDensity
    apply Finset.sum_congr rfl
    intro k _
    simp only [R36_binWeightE,R36_binWeight,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (tiltedActionP_nonneg a θ),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (tiltedActionP_le_one a θ))]
    change _ * (ENNReal.ofReal (positiveGammaDensity j (r-b*k))).toReal =
      _ * positiveGammaDensity j (r-b*k)
    have hp : 0 ≤ p := tiltedActionP_nonneg a θ
    have hq : 0 ≤ 1-p := sub_nonneg.mpr (tiltedActionP_le_one a θ)
    rw [ENNReal.toReal_ofReal (positiveGammaDensity_nonneg j _), ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal hq]
  · intro i _
    unfold R36_binWeightE F
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      ENNReal.ofReal_ne_top

theorem R36_referenceDensity_eq_finite (a : ℝ) {k : ℕ} (hk : 0 < k) (r : ℝ) :
    R41_physicalDensity a 0 k r = R36_mixedDensity k (k+1) a (actionP a) r := by
  rw [R41_physicalDensity_zero_eq_gamma, R36_gammaConvolved_eq_finite a 0 hk]
  simp [tiltedActionP]

#print axioms R36_referenceDensity_eq_finite
#print axioms R36_bernoulli_sum_test
#print axioms R36_binomial_test_step
end StrongMaximalEndpoint
