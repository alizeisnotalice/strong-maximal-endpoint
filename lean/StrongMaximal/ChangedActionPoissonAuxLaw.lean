import StrongMaximal.ChangedActionPoissonCommonTilt
import StrongMaximal.ChangedActionTiltCharacteristic

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable def R41_rateOneAux (a θ : ℝ) (j k : ℕ) : Measure ℝ :=
  gammaMeasure ((j:ℝ)+1) 1 ∗ tiltedBernoulliSumRateOne a θ k

theorem R41_rateOneAux_eq_density (a θ : ℝ) {j : ℕ} (hj : 0 < j) (k : ℕ) :
    R41_rateOneAux a θ j k =
      volume.withDensity (fun r => ENNReal.ofReal
        (R36_mixedDensity j k ((1-θ)*a) (tiltedActionP a θ) r)) := by
  change ((gammaMeasure ((j:ℝ)+1) 1).prod _).map _ = _
  rw [sum_gamma_withDensity j hj]
  congr 1
  funext r
  exact congrArg ENNReal.ofReal (R36_gammaConvolved_eq_finite a θ hj k r)

theorem R41_rateOneAux_extraGamma (a θ : ℝ) (k : ℕ) :
    R41_rateOneAux a θ (k+2) (k+1) = tiltedRateOneSum a θ (k+1) ∗ gammaMeasure 2 1 := by
  let μ := gammaMeasure ((k:ℝ)+1) 1
  let ν := tiltedBernoulliSumRateOne a θ (k+1)
  let β := gammaMeasure (2:ℝ) 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  letI : IsProbabilityMeasure β := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have e : tiltedRateOneSum a θ (k+1) = μ ∗ ν := tiltedRateOne_sum_gamma_bernoulli k a θ
  have h : μ ∗ β = gammaMeasure (((k+2:ℕ):ℝ)+1) 1 := by
    unfold μ β
    simpa only [Nat.cast_one,one_add_one_eq_two,show k+1+1=k+2 by omega] using R36_gamma_int_conv k 1
  calc
    R41_rateOneAux a θ (k+2) (k+1) = (μ ∗ β) ∗ ν := by unfold R41_rateOneAux; rw [h]
    _ = μ ∗ (β ∗ ν) := Measure.conv_assoc _ _ _
    _ = μ ∗ (ν ∗ β) := by rw [Measure.conv_comm β ν]
    _ = (μ ∗ ν) ∗ β := (Measure.conv_assoc _ _ _).symm
    _ = _ := by rw [← e]

theorem R41_rateOneAux_first (a θ : ℝ) (n : ℕ) :
    R41_rateOneAux a θ (n+4) (n+3) = tiltedRateOneSum a θ (n+3) ∗ gammaMeasure 2 1 := by
  simpa only [show n+2+2=n+4 by omega,show n+2+1=n+3 by omega]
    using R41_rateOneAux_extraGamma a θ (n+2)

theorem R41_rateOneAux_second (a θ : ℝ) (n : ℕ) :
    R41_rateOneAux a θ (n+2) (n+1) = tiltedRateOneSum a θ (n+1) ∗ gammaMeasure 2 1 :=
  R41_rateOneAux_extraGamma a θ n

theorem R41_centeredTiltedSum_rateOne_map (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    centeredTiltedSum a θ n =
      (tiltedRateOneSum a θ n).map (fun x => (1-θ)⁻¹*x-(n:ℝ)*saddleMean a θ) := by
  let S := fun z : Fin n → ℝ => ∑ i, z i
  let h := fun x : ℝ => (1-θ)⁻¹*x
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
  let f := fun x : ℝ => h x - (n:ℝ)*saddleMean a θ
  have hf : Measurable f := hh.sub_const _
  have hf' : Measurable (fun z : Fin n → ℝ => S z-(n:ℝ)*saddleMean a θ) := hS.sub_const _
  unfold centeredTiltedSum tiltedRateOneSum
  change ((Measure.pi (fun _ : Fin n => tiltedIncrement a θ)).map
    (fun z : Fin n → ℝ => S z-(n:ℝ)*saddleMean a θ)) =
      ((Measure.pi (fun _ : Fin n => tiltedIncrementRateOne a θ)).map S).map f
  rw [hre,Measure.map_map hf' hg,Measure.map_map hf hS]
  congr 1
  funext z
  simp only [Function.comp_apply,f,S,h,Finset.mul_sum]

#print axioms R41_rateOneAux_eq_density
#print axioms R41_rateOneAux_first
#print axioms R41_rateOneAux_second
#print axioms R41_centeredTiltedSum_rateOne_map
end StrongMaximalEndpoint
