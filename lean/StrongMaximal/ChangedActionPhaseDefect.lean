import StrongMaximal.ChangedActionPhaseEnvelope

open MeasureTheory Set Filter
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- The centered quadratic phase defect is integrable against any law
dominated by the all-action R41 exponential envelope. The two oscillation
hypotheses are still explicit: this is not the actual Bellman phase yet. -/
theorem R41_phaseResidual_bound (νlaw : Measure ℝ) (C t θ A B ell : ℝ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hell : 0 < ell)
    (hShort : A*θ^2 ≤ 1/6) (hLong : B*θ^2 ≤ ((11/12:ℝ)*ell)/2)
    (hDom : ∀ (F : ℝ → ℝ≥0∞), Measurable F → (∫⁻ z, F z ∂νlaw) ≤
      ∫⁻ z, ENNReal.ofReal (if 0 ≤ z then C*Real.exp (-(11/12:ℝ)*z) else 0)*F z)
    (D : ℝ → ℝ) (hD : Measurable D)
    (hLocal : ∀ z, 0 ≤ z → z ≤ ell*t*θ → |D z| ≤ A*θ^2*(1+z))
    (hGlobal : ∀ z, 0 ≤ z → |D z| ≤ B*t*θ^3) :
    Integrable (fun z => R41_phaseResidual (D z)) νlaw ∧
    (∫ z, R41_phaseResidual (D z) ∂νlaw) ≤
      (C*(A^2*changedActionMomentConst*Real.exp (1/6)+
        (6/11)*B^2*(8/((11/12:ℝ)*ell)^2)))*θ^4 := by
  let L := ell*t*θ
  let R := fun z => R41_phaseResidual (D z)
  let U := fun z => if 0 ≤ z then Real.exp (-(11/12:ℝ)*z)*R z else 0
  let S := R41_phaseShort A θ
  let T := R41_phaseLong t θ B L
  have hR : Measurable R := by
    unfold R R41_phaseResidual
    fun_prop
  have hR0 (z : ℝ) : 0 ≤ R z := by unfold R R41_phaseResidual; positivity
  have hU : Measurable U := by
    unfold U
    exact Measurable.ite measurableSet_Ici ((by fun_prop : Measurable (fun z : ℝ =>
      Real.exp (-(11/12:ℝ)*z))).mul hR) measurable_const
  have hU0 (z : ℝ) : 0 ≤ U z := by unfold U; split_ifs <;> positivity [hR0 z]
  obtain ⟨hS,hSint⟩ := R41_phaseShort_integral A θ
  obtain ⟨hT,hTint⟩ := R41_phaseLong_integral t θ B L
  have hpt (z : ℝ) : U z ≤ S z+T z :=
    R41_phase_envelope_pointwise t θ A B L ht hθ hA hB hShort D hLocal hGlobal z
  have hUint : Integrable U :=
    (hS.add hT).mono' hU.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hU0 z)]
      exact hpt z)
  have hLong' := R41_phase_large_jump ht hθ (show 0 < (11/12:ℝ)*ell by positivity) hLong
  have hLong'' : (∫ z, T z) ≤
      (6/11)*B^2*((8/((11/12:ℝ)*ell)^2)*θ^4) := by
    rw [hTint]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    convert hLong' using 1
    unfold L
    ring_nf
  have hUB : (∫ z, U z) ≤
      (A^2*changedActionMomentConst*Real.exp (1/6) + (6/11)*B^2*(8/((11/12:ℝ)*ell)^2))*θ^4 := by
    calc
      _ ≤ ∫ z, S z+T z := integral_mono hUint (hS.add hT) hpt
      _ = _ + (∫ z, T z) := by rw [integral_add hS hT,hSint]
      _ ≤ _ := (add_le_add le_rfl hLong'').trans_eq (by ring)
  have hCU : Integrable (fun z => C*U z) := hUint.const_mul C
  have hCU0 (z : ℝ) : 0 ≤ C*U z := mul_nonneg hC (hU0 z)
  have hDom' : (∫⁻ z, ENNReal.ofReal (R z) ∂νlaw) ≤ ∫⁻ z, ENNReal.ofReal (C*U z) := by
    refine (hDom _ (ENNReal.measurable_ofReal.comp hR)).trans_eq ?_
    apply lintegral_congr
    intro z
    by_cases hz : 0 ≤ z
    · simp only [U,ite_eq_left hz,Function.comp_apply]
      rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
      congr 1
      ring
    · simp [U,hz]
  have hFin : (∫⁻ z, ENNReal.ofReal (C*U z)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hCU.aestronglyMeasurable
      (Eventually.of_forall hCU0)).2 hCU
  have hRint : Integrable R νlaw :=
    (lintegral_ofReal_ne_top_iff_integrable hR.aestronglyMeasurable
      (Eventually.of_forall hR0)).1 (ne_top_of_le_ne_top hFin hDom')
  refine ⟨hRint,?_⟩
  calc
    _ ≤ ∫ z, C*U z := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hR0) hR.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hCU0) hCU.aestronglyMeasurable]
      exact ENNReal.toReal_mono hFin hDom'
    _ = C*(∫ z, U z) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hUB hC).trans_eq (by ring)

#print axioms R41_phaseResidual_bound

/-- R41 (14) with its phase oscillation estimates stated as hypotheses. The
envelope handles all jumps, not only a bounded truncation of the law. -/
theorem R41_phase_log_defect_bound (νlaw : Measure ℝ) [IsProbabilityMeasure νlaw]
    (C t θ A B ell : ℝ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hell : 0 < ell)
    (hShort : A*θ^2 ≤ 1/6) (hLong : B*θ^2 ≤ ((11/12:ℝ)*ell)/2)
    (hDom : ∀ (F : ℝ → ℝ≥0∞), Measurable F → (∫⁻ z, F z ∂νlaw) ≤
      ∫⁻ z, ENNReal.ofReal (if 0 ≤ z then C*Real.exp (-(11/12:ℝ)*z) else 0)*F z)
    (f : ℝ → ℝ) (b : ℝ)
    (hF : Measurable f) (hf : Integrable f νlaw)
    (hE : Integrable (fun z => Real.exp (f z-b)) νlaw)
    (hLocal : ∀ z, 0 ≤ z → z ≤ ell*t*θ → |f z-b| ≤ A*θ^2*(1+z))
    (hGlobal : ∀ z, 0 ≤ z → |f z-b| ≤ B*t*θ^3) :
    Real.log (∫ z, Real.exp (f z) ∂νlaw) - ∫ z, f z ∂νlaw ≤
      (C*(A^2*changedActionMomentConst*Real.exp (1/6)+
        (6/11)*B^2*(8/((11/12:ℝ)*ell)^2)))*θ^4 := by
  obtain ⟨hR,hb⟩ := R41_phaseResidual_bound νlaw C t θ A B ell hC ht hθ hA hB hell
    hShort hLong hDom (fun z => f z-b) (hF.sub measurable_const) hLocal hGlobal
  exact (R41_phase_jensen_defect νlaw f b hf hE hR).trans hb

#print axioms R41_phase_log_defect_bound
end StrongMaximalEndpoint
