import StrongMaximal.ChangedActionR43AdjacentDensityLaw

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R43_centered_single_increment_map (a θ : ℝ) (hθ : θ<1) :
    centeredTiltedSum a θ 1=(tiltedIncrement a θ).map (fun z => z-saddleMean a θ) := by
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  rw [show (1:ℕ)=0+1 by decide,centeredTiltedSum_succ_law a θ hθ 0,R41_centeredTiltedSum_zero a θ hθ]
  change (μ.prod (Measure.dirac 0)).map (fun z : ℝ×ℝ => z.1+z.2-y)=μ.map (fun z => z-y)
  rw [Measure.prod_dirac,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

theorem R43_shifted_product_eq_convolution (μ ν : Measure ℝ) [SFinite ν] (y : ℝ) :
    (μ.prod ν).map (fun p : ℝ×ℝ => p.2-(y-p.1))=(μ.map (fun z => z-y)) ∗ ν := by
  let X := fun z : ℝ => z-y
  let A := fun z : ℝ×ℝ => z.1+z.2
  have hX : Measurable X := by unfold X; fun_prop
  have hA : Measurable A := by unfold A; fun_prop
  have h := Measure.map_prod_map μ ν hX (measurable_id : Measurable (id:ℝ→ℝ))
  rw [Measure.map_id] at h
  change _ = ((μ.map X).prod ν).map A
  rw [h,Measure.map_map hA (hX.prodMap measurable_id)]
  congr 1
  funext z
  change z.2-(y-z.1)=(z.1-y)+z.2
  ring

private theorem R43_aux_law_probability (a θ : ℝ) (j k t : ℕ) (b : ℝ) :
    IsProbabilityMeasure ((R41_rateOneAux a θ j k).map (R41_auxAffine a θ t b)) := by
  let μ := R41_rateOneAux a θ j k
  letI : IsProbabilityMeasure (gammaMeasure ((j:ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  letI : IsProbabilityMeasure μ := by unfold μ R41_rateOneAux; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (R41_auxAffine a θ t b) by unfold R41_auxAffine; fun_prop).aemeasurable).2 inferInstance

set_option maxHeartbeats 4200000 in
/-- Both auxiliary gamma/Bernoulli laws advance by the same centered tilted
increment when the dimension and the physical clock advance together. -/
theorem R43_adjacent_auxiliary_law (a θ b : ℝ) (hθ : θ<1) (k t : ℕ) :
    let μ := tiltedIncrement a θ
    let y := saddleMean a θ
    let ν := (R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)
    (R41_rateOneAux a θ (k+3) (k+2)).map (R41_auxAffine a θ (t+1) b) =
      (μ.prod ν).map (fun p : ℝ×ℝ => p.2-(y-p.1)) := by
  intro μ y ν
  let G := (R41_rateOneAux a θ (k+3) (k+2)).map (R41_auxAffine a θ (t+1) b)
  letI : IsProbabilityMeasure ν := R43_aux_law_probability a θ _ _ _ b
  letI : IsProbabilityMeasure G := R43_aux_law_probability a θ _ _ _ b
  letI : IsProbabilityMeasure (centeredTiltedSum a θ 1) := R41_centeredTiltedSum_probability a θ 1 hθ
  change G=_
  rw [R43_shifted_product_eq_convolution,← R43_centered_single_increment_map a θ hθ]
  apply Measure.ext_of_charFun
  funext u
  have h := R41_aux_extra_gamma_char a θ u b hθ (k+1) (t+1)
  have h' := R41_aux_extra_gamma_char a θ u b hθ k t
  simp only [show k+1+2=k+3 by omega] at h
  change charFun G u=_ at h
  change charFun ν u=_ at h'
  rw [charFun_conv,R41_trueCenteredFactor_eq_charFun a θ u hθ,h,h']
  have e : (b:ℂ)+(((k+1+1:ℕ):ℝ):ℂ)*(saddleMean a θ:ℂ)-
      (((t+1:ℕ):ℝ):ℂ)*(saddleMean a θ:ℂ) =
      (b:ℂ)+(((k+1:ℕ):ℝ):ℂ)*(saddleMean a θ:ℂ)-((t:ℝ):ℂ)*(saddleMean a θ:ℂ) := by push_cast; ring
  rw [e,pow_succ (R41_trueCenteredFactor a θ u) (k+1)]
  ring

set_option maxHeartbeats 4400000 in
theorem R43_actual_auxiliary_density_succ (a θ b : ℝ) (n t : ℕ) (hn : 0< n)
    (ha : |(1-θ)*a|≤3) (hθ : θ<1) (r : ℝ) :
    R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) b r =
      ∫ z,R41_auxPhysicalDensity a θ (n+15) (n+14) t b (r+(saddleMean a θ-z)) ∂tiltedIncrement a θ := by
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  let g := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
  let G := R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) b
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hL : (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x))=
      (μ.prod ((volume:Measure ℝ).withDensity (fun v => ENNReal.ofReal (g v)))).map
        (fun z : ℝ×ℝ => z.2-(y-z.1)) := by
    have H := R43_adjacent_auxiliary_law a θ b hθ (n+13) t
    simp only [show n+13+2=n+15 by omega,show n+13+1=n+14 by omega,show n+13+3=n+16 by omega] at H
    have e₀ := R41_auxPhysicalDensity_law a θ hθ (j:=n+15) (by omega) (n+14) t b
    have e₁ := R41_auxPhysicalDensity_law a θ hθ (j:=n+16) (by omega) (n+15) (t+1) b
    change (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) b x))=
      (μ.prod ((volume:Measure ℝ).withDensity (fun v =>
        ENNReal.ofReal (R41_auxPhysicalDensity a θ (n+15) (n+14) t b v)))).map _ 
    rw [← e₀,← e₁]
    exact H
  obtain ⟨C,hC,HC⟩ := R36_aux_signed_value_le
  let B := (1-θ)*C/Real.sqrt (n:ℝ)
  exact R43_shifted_measure_density_pointwise μ g G (fun z => y-z)
    (R41_auxPhysicalDensity_continuous a θ _ _ _ _) (R41_auxPhysicalDensity_continuous a θ _ _ _ _)
    (by fun_prop) (R41_auxPhysicalDensity_nonneg a θ hθ _ _ _ _) (R41_auxPhysicalDensity_nonneg a θ hθ _ _ _ _)
    B (fun v => HC a θ b v n t ha hθ hn) hL r

#print axioms R43_adjacent_auxiliary_law
#print axioms R43_actual_auxiliary_density_succ
end StrongMaximalEndpoint
