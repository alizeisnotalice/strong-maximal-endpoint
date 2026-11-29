import StrongMaximal.TiltedPhysicalDerivative

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def terminalTiltWeight (N : ℕ) (θ : ℝ) (x : ℝ) : ℝ≥0∞ :=
  weightExp (θ*x)*upperPayoffModel N x

theorem measurable_terminalTiltWeight (N : ℕ) (θ : ℝ) :
    Measurable (terminalTiltWeight N θ) :=
  (measurable_weightExp.comp (by fun_prop)).mul (measurable_upperPayoffModel N)

/-- Exact recursion of the literal iid tilted centered sum measures. -/
theorem centeredTiltedSum_succ_law (a θ : ℝ) (hθ : θ < 1) (t : ℕ) :
    centeredTiltedSum a θ (t+1) =
      ((tiltedIncrement a θ).prod (centeredTiltedSum a θ t)).map
        (fun z : ℝ×ℝ => z.1+z.2-saddleMean a θ) := by
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  let I := Fin (t+1)
  let i : I := 0
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : I => ℝ) i
  let P : Measure (Fin t → ℝ) := Measure.pi (fun _ => μ)
  let Q : Measure (I → ℝ) := Measure.pi (fun _ => μ)
  let S : (Fin t → ℝ) → ℝ := fun z => (∑ j, z j)-(t:ℝ)*y
  let A : ℝ×(Fin t → ℝ) → ℝ×ℝ := Prod.map id S
  let B : ℝ×ℝ → ℝ := fun z => z.1+z.2-y
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hS : Measurable S := by unfold S; fun_prop
  have hA : Measurable A := measurable_id.prodMap hS
  have hB : Measurable B := (measurable_fst.add measurable_snd).sub_const _
  have hE : Q.map E = μ.prod P :=
    (measurePreserving_piFinSuccAbove (fun _ : I => μ) i).map_eq
  have hfun : (fun z : I → ℝ => (∑ j,z j)-((t+1:ℕ):ℝ)*y) = B ∘ A ∘ E := by
    funext z
    have h := Fin.sum_univ_succAbove z i
    change (∑ j, z j)-((t+1:ℕ):ℝ)*y =
      z i + ((∑ j : Fin t, z (i.succAbove j))-(t:ℝ)*y)-y
    rw [h,Nat.cast_succ]
    ring
  change Q.map _ = (μ.prod (P.map S)).map B
  rw [hfun, ← Measure.map_map hB (hA.comp E.measurable), ← Measure.map_map hA E.measurable, hE]
  have hA_map : (μ.prod P).map A = μ.prod (P.map S) := by
    unfold A
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]
  rw [hA_map]

theorem centeredWeightedPayoff_eq_actual_convolution (a θ : ℝ) (N t : ℕ)
    (hθ : θ < 1) (x : ℝ) :
    centeredWeightedPayoff a θ N t x =
      ∫⁻ z, terminalTiltWeight N θ (x-z) ∂centeredTiltedSum a θ t := by
  let μ := tiltedIncrement a θ
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  induction t generalizing x with
  | zero =>
    have h0 : centeredTiltedSum a θ 0 = Measure.dirac 0 := by
      unfold centeredTiltedSum
      simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_mul,sub_zero]
      rw [Measure.map_const, measure_univ, one_smul]
    have hm : Measurable (fun z : ℝ => terminalTiltWeight N θ (x-z)) :=
      (measurable_terminalTiltWeight N θ).comp (measurable_const.sub measurable_id)
    rw [h0, lintegral_dirac' _ hm]
    simp [centeredWeightedPayoff, terminalTiltWeight]
  | succ t ih =>
    let Q := centeredTiltedSum a θ t
    let y := saddleMean a θ
    letI : IsProbabilityMeasure Q := by
      unfold Q centeredTiltedSum
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable (fun z : Fin t → ℝ => (∑ j, z j)-(t:ℝ)*y) by fun_prop).aemeasurable).2 inferInstance
    change (∫⁻ z, centeredWeightedPayoff a θ N t (x+y-z) ∂μ) = _
    rw [centeredTiltedSum_succ_law a θ hθ t]
    have hm : Measurable (fun z : ℝ => terminalTiltWeight N θ (x-z)) :=
      (measurable_terminalTiltWeight N θ).comp (measurable_const.sub measurable_id)
    have hh : Measurable (fun z : ℝ×ℝ => z.1+z.2-y) :=
      (measurable_fst.add measurable_snd).sub_const _
    rw [lintegral_map hm hh]
    have tint : Measurable (fun z : ℝ×ℝ => terminalTiltWeight N θ (x-(z.1+z.2-y))) :=
      hm.comp hh
    change (∫⁻ z, centeredWeightedPayoff a θ N t (x+y-z) ∂μ) =
      ∫⁻ z : ℝ×ℝ, terminalTiltWeight N θ (x-(z.1+z.2-y)) ∂(μ.prod Q)
    rw [lintegral_prod _ tint.aemeasurable]
    apply lintegral_congr
    intro z
    rw [ih]
    apply lintegral_congr
    intro w
    rw [show x+y-z-w=x-(z+w-y) by ring]

/-- Exact payoff convolution with the checked continuous physical density,
including the true finite-N terminal profile of R41. -/
theorem centeredWeightedPayoff_eq_density (a θ : ℝ) (N : ℕ) {k : ℕ}
    (hk : 0 < k) (hθ : θ < 1) (x : ℝ) :
    centeredWeightedPayoff a θ N (k+1) x =
      ∫⁻ z : ℝ, ENNReal.ofReal (actualCenteredTiltedDensity a θ k z)*terminalTiltWeight N θ (x-z) := by
  rw [centeredWeightedPayoff_eq_actual_convolution a θ N (k+1) hθ x,
    centeredTiltedSum_actual_density a θ hk hθ]
  have hh : Measurable (fun z : ℝ => ENNReal.ofReal (actualCenteredTiltedDensity a θ k z)) := by
    unfold actualCenteredTiltedDensity
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.mul ((actualTiltedStandardizedDensity_continuous a θ hk).measurable.comp
      (measurable_id.div_const _))
  have hg : Measurable (fun z : ℝ => terminalTiltWeight N θ (x-z)) :=
    (measurable_terminalTiltWeight N θ).comp (measurable_const.sub measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hh hg]
  rfl

#print axioms centeredTiltedSum_succ_law
#print axioms centeredWeightedPayoff_eq_actual_convolution
#print axioms centeredWeightedPayoff_eq_density
end StrongMaximalEndpoint
