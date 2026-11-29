import FixedFourierFarTail
import StrongMaximal.IntegerGamma

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory

noncomputable def fixedBernoulliSumLaw {n : ℕ} (a : Fin n → ℝ) : Measure ℝ :=
  (Measure.pi (fun i : Fin n => scaledBernoulliLaw (a i))).map
    (fun z : Fin n → ℝ => ∑ i, z i)

/-- True fixed witness law is the sum of an independent integer-shape Gamma
and the sum of its scaled Bernoulli moves; no distributional approximation. -/
theorem fixedSum_gamma_bernoulli (n : ℕ) (a : Fin (n+1) → ℝ) :
    fixedIncrementSumLaw a =
      ((gammaMeasure ((n:ℝ)+1) 1).prod (fixedBernoulliSumLaw a)).map
        (fun z : ℝ × ℝ => z.1+z.2) := by
  let I := Fin (n+1)
  let E : I → Measure ℝ := fun _ => expMeasure 1
  let B : I → Measure ℝ := fun i => scaledBernoulliLaw (a i)
  let h : ℝ × ℝ → ℝ := fun z => z.1+z.2
  let s : (I → ℝ) → ℝ := fun z => ∑ i, z i
  let F := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  let pm := Measure.pi (fun i : I => (E i).prod (B i))
  have hE (i : I) : IsProbabilityMeasure (E i) := isProbabilityMeasure_expMeasure zero_lt_one
  have hB (i : I) : IsProbabilityMeasure (B i) := scaledBernoulliLaw_probability _
  have hh : Measurable h := measurable_fst.add measurable_snd
  have hs : Measurable s := by unfold s; fun_prop
  have hc : Measurable (fun z : I → ℝ × ℝ => fun i : I => h (z i)) := by
    exact Measurable.of_eval (fun i => hh.comp (measurable_pi_apply i))
  have hm (i : I) : SigmaFinite (((E i).prod (B i)).map h) := by
    rw [show ((E i).prod (B i)).map h = incrementLaw (a i) from incrementLaw_independent_sum _]
    infer_instance
  have hp := Measure.pi_map_pi (μ := fun i : I => (E i).prod (B i)) (f := fun _ => h)
    (fun _ => hh.aemeasurable)
  have hleft : pm.map (fun z : I → ℝ × ℝ => fun i : I => h (z i)) =
      Measure.pi (fun i : I => incrementLaw (a i)) := by
    simpa only [pm, show ∀ i : I, ((E i).prod (B i)).map h = incrementLaw (a i)
      from fun i => incrementLaw_independent_sum (a i)] using hp
  have sigE : ∀ i : I, SigmaFinite (E i) := fun i => by have := hE i; infer_instance
  have sigB : ∀ i : I, SigmaFinite (B i) := fun i => by have := hB i; infer_instance
  have he := (@measurePreserving_arrowProdEquivProdArrow ℝ ℝ I _ _ _ E B sigE sigB).map_eq
  have hfun : s ∘ (fun z : I → ℝ × ℝ => fun i : I => h (z i)) =
      h ∘ (Prod.map s s) ∘ F := by
    funext z
    change (∑ i, ((z i).1 + (z i).2)) = (∑ i, (z i).1) + (∑ i, (z i).2)
    exact Finset.sum_add_distrib
  unfold fixedIncrementSumLaw
  change (Measure.pi (fun i : I => incrementLaw (a i))).map s = _
  rw [← hleft, Measure.map_map hs hc, hfun, ← Measure.map_map hh ((hs.prodMap hs).comp F.measurable),
    ← Measure.map_map (hs.prodMap hs) F.measurable]
  change ((pm.map F).map (Prod.map s s)).map h = _
  rw [show pm.map F = (Measure.pi E).prod (Measure.pi B) from he]
  rw [← Measure.map_prod_map (Measure.pi E) (Measure.pi B) hs hs]
  change (((Measure.pi E).map s).prod ((Measure.pi B).map s)).map h = _
  rw [show (Measure.pi E).map s = gammaMeasure ((n:ℝ)+1) 1 from sum_exp_gamma n]

  rfl

#print axioms fixedSum_gamma_bernoulli
end StrongMaximalEndpoint
