import StrongMaximal.ChangedActionR36ProfileIntegrability

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R36_exp_jensen_weighted {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (w : ℝ→ℝ) (hw : Measurable w) (b W L k M : ℝ)
    (hW : 0≤W) (hb : 0≤b) (hbW : b≤W) (hL : 0≤L)
    (hBound : ∀ᵐ z ∂ν, 0≤w z ∧ w z≤W)
    (hOsc : ∀ᵐ z ∂ν, 0≤z ∧ |w z-b|≤L*z*Real.exp (k*z))
    (hInt : Integrable (fun z => z^2*Real.exp (2*k*z)) ν)
    (hM : (∫ z,z^2*Real.exp (2*k*z) ∂ν)≤M) :
    (∫ z,Real.exp (w z) ∂ν)-Real.exp (∫ z,w z ∂ν)≤
      Real.exp W/2*L^2*M := by
  let I := ∫ z,w z ∂ν
  let B := (Real.exp W/2)*L^2
  let H := fun z : ℝ => z^2*Real.exp (2*k*z)
  have hWi : Integrable w ν := by
    refine (integrable_const W).mono' hw.aestronglyMeasurable ?_
    filter_upwards [hBound] with z hz
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  have hEi : Integrable (fun z => Real.exp (w z)) ν := by
    refine (integrable_const (Real.exp W)).mono' (hw.exp.aestronglyMeasurable) ?_
    filter_upwards [hBound] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr hz.2
  have hHB : ∀ᵐ z ∂ν, Real.exp (w z)≤
      Real.exp b*(1+(w z-b))+B*H z := by
    filter_upwards [hBound,hOsc] with z hz hD
    have hX := R41_exp_quadratic_upper (w z-b)
    have hZ := mul_le_mul_of_nonneg_left hX (Real.exp_nonneg b)
    have hP : Real.exp b*Real.exp (w z-b)=Real.exp (w z) := by rw [← Real.exp_add]; congr 1; ring
    rw [hP] at hZ
    have hO := pow_le_pow_left₀ (abs_nonneg _) hD.2 2
    rw [sq_abs,mul_pow,mul_pow,← Real.exp_nat_mul] at hO
    norm_num at hO
    have ee : b+max 0 (w z-b) = max b (w z) := by
      rw [add_max,add_zero,show b+(w z-b)=w z by ring]
    have hEW : Real.exp b*Real.exp (max 0 (w z-b))≤Real.exp W := by
      rw [← Real.exp_add,ee]
      exact Real.exp_le_exp.mpr (max_le hbW hz.2)
    have H₁ := mul_le_mul hEW hO (sq_nonneg (w z-b)) (by positivity)
    have ee' : 2*(k*z)=2*k*z := by ring
    rw [ee'] at H₁
    unfold B H
    nlinarith only [hZ,H₁]
  have hAi : Integrable (fun z => Real.exp b*(1+(w z-b))) ν :=
    ((integrable_const (1:ℝ)).add (hWi.sub (integrable_const b))).const_mul _
  have hBi := hInt.const_mul B
  have hBig := integral_mono_ae hEi (hAi.add hBi) hHB
  have hSplit : (∫ z,Real.exp b*(1+(w z-b))+B*H z ∂ν)=
      (∫ z,Real.exp b*(1+(w z-b)) ∂ν)+(∫ z,B*H z ∂ν) := integral_add hAi hBi
  change _≤(∫ z,Real.exp b*(1+(w z-b))+B*H z ∂ν) at hBig
  rw [hSplit,integral_const_mul,integral_const_mul,
    show (∫ z,1+(w z-b) ∂ν)= (∫ _ : ℝ, (1:ℝ) ∂ν)+(∫ z,w z-b ∂ν) from
      integral_add (integrable_const 1) (hWi.sub (integrable_const _)),
    show (∫ z,w z-b ∂ν)=(∫ z,w z ∂ν)-(∫ _ : ℝ,b ∂ν) from
      integral_sub hWi (integrable_const b),integral_const,integral_const] at hBig
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hBig
  have hU := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (I-b)) (Real.exp_nonneg b)
  have ee : Real.exp b*Real.exp (I-b)=Real.exp I := by rw [← Real.exp_add]; congr 1; ring
  rw [ee] at hU
  have hh := mul_le_mul_of_nonneg_left hM (show 0≤B by unfold B; positivity)
  change _≤B*M
  change (∫ z,Real.exp (w z) ∂ν)≤Real.exp b*(1+(I-b))+B*(∫ z,H z ∂ν) at hBig
  nlinarith only [hBig,hU,hh]

#print axioms R36_exp_jensen_weighted
end StrongMaximalEndpoint
