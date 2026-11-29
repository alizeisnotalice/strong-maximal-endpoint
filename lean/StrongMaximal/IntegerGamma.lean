import StrongMaximal.CubeHeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Interval

noncomputable def intGammaDensity (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (x^k * Real.exp (-x) / (k.factorial : ℝ)) else 0

theorem intGammaDensity_eq (k : ℕ) (x : ℝ) :
    intGammaDensity k x = gammaPDF ((k : ℝ)+1) 1 x := by
  by_cases hx : 0 ≤ x
  · rw [intGammaDensity, ite_eq_left hx, gammaPDF_of_nonneg hx, Real.Gamma_nat_eq_factorial,
      show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast, Real.one_rpow, one_mul]
    congr 1
    ring
  · rw [intGammaDensity, ite_eq_right hx, gammaPDF_of_neg (lt_of_not_ge hx)]

theorem intGammaDensity_conv (k : ℕ) :
    intGammaDensity k ⋆ₗ intGammaDensity 0 = intGammaDensity (k+1) := by
  funext x
  rw [lconvolution_def]
  have heq (y : ℝ) :
      intGammaDensity k y * intGammaDensity 0 (-y+x) =
        (Icc 0 x).indicator (fun y => ENNReal.ofReal
          ((Real.exp (-x) / (k.factorial : ℝ)) * y^k)) y := by
    by_cases hy : 0 ≤ y
    · by_cases hxy : y ≤ x
      · have hp : 0 ≤ -y+x := by linarith
        have hy' : y ∈ Icc 0 x := ⟨hy,hxy⟩
        simp only [intGammaDensity, ite_eq_left hy, ite_eq_left hp,
          Set.indicator_of_mem hy', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ y ^ k * Real.exp (-y) / (k.factorial : ℝ))]
        congr 1
        rw [show y ^ k * Real.exp (-y) / (k.factorial : ℝ) * Real.exp (-(-y+x)) =
          (Real.exp (-y) * Real.exp (-(-y+x))) / (k.factorial : ℝ) * y ^ k by ring,
          ← Real.exp_add, show -y + -(-y + x) = -x by ring]
      · have hp : ¬0 ≤ -y+x := by linarith
        simp only [intGammaDensity, ite_eq_right hp, mul_zero]
        rw [Set.indicator_of_notMem]
        exact fun he => hxy he.2
    · simp only [intGammaDensity, ite_eq_right hy, zero_mul]
      rw [Set.indicator_of_notMem]
      exact fun he => hy he.1
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 x)]
        fun y => (Real.exp (-x) / (k.factorial : ℝ)) * y ^ k :=
      ae_restrict_of_forall_mem measurableSet_Icc fun y hy =>
        mul_nonneg (by positivity) (pow_nonneg hy.1 _)
    have hfi : IntegrableOn (fun y : ℝ => (Real.exp (-x) / (k.factorial : ℝ)) * y ^ k)
        (Icc 0 x) := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
      exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hpos, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx, integral_pow, intGammaDensity, ite_eq_left hx]
    congr 1
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hfac.ne', hk.ne']

  · rw [Icc_eq_empty hx, Measure.restrict_empty, lintegral_zero_measure,
      intGammaDensity, ite_eq_right hx]

theorem gamma_int_conv_exp (k : ℕ) :
    gammaMeasure ((k : ℝ)+1) 1 ∗ expMeasure 1 =
      gammaMeasure (((k+1 : ℕ) : ℝ)+1) 1 := by
  unfold expMeasure gammaMeasure
  have hzero : gammaPDF 1 1 = intGammaDensity 0 := by
    funext x
    simpa using (intGammaDensity_eq 0 x).symm
  rw [hzero]
  have hpdf (j : ℕ) : gammaPDF ((j : ℝ)+1) 1 = intGammaDensity j :=
    funext fun x => (intGammaDensity_eq j x).symm
  rw [hpdf, hpdf]
  rw [conv_withDensity_eq_lconvolution, intGammaDensity_conv]
  all_goals exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

#print axioms intGammaDensity_eq
#print axioms intGammaDensity_conv
#print axioms gamma_int_conv_exp

theorem sum_exp_gamma (k : ℕ) :
    (Measure.pi (fun _ : Fin (k+1) => expMeasure 1)).map (fun z => ∑ i, z i) =
      gammaMeasure ((k : ℝ)+1) 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction k with
  | zero =>
    have h := (measurePreserving_funUnique (expMeasure 1) (Fin 1)).map_eq
    change (Measure.pi (fun _ : Fin 1 => expMeasure 1)).map
      (fun z => z default) = expMeasure 1 at h
    simpa [Fin.sum_univ_one, expMeasure] using h
  | succ k ih =>
    let i : Fin ((k+1)+1) := 0
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((k+1)+1) => ℝ) i
    let P : Measure (Fin (k+1) → ℝ) := Measure.pi (fun _ => expMeasure 1)
    let Q : Measure (Fin ((k+1)+1) → ℝ) := Measure.pi (fun _ => expMeasure 1)
    let A : ℝ × (Fin (k+1) → ℝ) → ℝ × ℝ := Prod.map id (fun z => ∑ j, z j)
    let B : ℝ × ℝ → ℝ := fun z => z.1 + z.2
    have hmA : Measurable A := by dsimp [A]; fun_prop
    have hmB : Measurable B := by dsimp [B]; fun_prop
    have hE : Q.map E = (expMeasure 1).prod P :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin ((k+1)+1) => expMeasure 1) i).map_eq
    have hsum : (fun z : Fin ((k+1)+1) → ℝ => ∑ j, z j) = B ∘ A ∘ E := by
      funext z
      exact Fin.sum_univ_succAbove z i
    change Q.map _ = _
    rw [hsum, ← Measure.map_map hmB (hmA.comp E.measurable), ← Measure.map_map hmA E.measurable, hE]
    have hprod : ((expMeasure 1).prod P).map A =
        (expMeasure 1).prod (gammaMeasure ((k : ℝ)+1) 1) := by
      dsimp only [A]
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
      exact congrArg ((expMeasure 1).prod) ih
    rw [hprod]
    change expMeasure 1 ∗ gammaMeasure ((k : ℝ)+1) 1 = _
    have : IsProbabilityMeasure (gammaMeasure ((k : ℝ)+1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    rw [Measure.conv_comm, gamma_int_conv_exp]

theorem cube_height_gamma (k : ℕ) :
    (cubeUniform (k+1)).map receiverHeight = gammaMeasure ((k : ℝ)+1) 1 := by
  exact cube_height_map_sum_exp.trans (sum_exp_gamma k)

#print axioms sum_exp_gamma
#print axioms cube_height_gamma

end StrongMaximalEndpoint

