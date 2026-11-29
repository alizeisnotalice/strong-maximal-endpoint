import StrongMaximal.SaddleCorrection
import StrongMaximal.OuterRightBarrier

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def weightExp (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem weightExp_mul (x y : ℝ) : weightExp x * weightExp y = weightExp (x+y) := by
  unfold weightExp
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos x).le]

@[fun_prop] theorem measurable_weightExp : Measurable weightExp := by unfold weightExp; fun_prop

theorem weightExp_pos (x : ℝ) : 0 < weightExp x := by
  unfold weightExp
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem weightExp_ne_top (x : ℝ) : weightExp x ≠ ⊤ := ENNReal.ofReal_ne_top

noncomputable def actionMGF (a θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, weightExp (θ*z) ∂incrementLaw a

theorem actionMGF_ne_top (a θ : ℝ) (hθ : θ < 1) : actionMGF a θ ≠ ⊤ := by
  unfold actionMGF weightExp
  rw [incrementLaw_mgf a hθ]
  exact ENNReal.ofReal_ne_top

theorem actionMGF_pos (a θ : ℝ) (hθ : θ < 1) : 0 < actionMGF a θ := by
  unfold actionMGF weightExp
  rw [incrementLaw_mgf a hθ]
  apply ENNReal.ofReal_pos.mpr
  apply mul_pos (inv_pos.mpr (sub_pos.mpr hθ))
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (actionP_le_one a))
    (mul_pos (actionP_pos a) (Real.exp_pos _))

/-- Exact exponentially tilted law `q_a(z) e^{θz}/M_a(θ)`. -/
noncomputable def tiltedIncrement (a θ : ℝ) : Measure ℝ :=
  (actionMGF a θ)⁻¹ • (incrementLaw a).withDensity (fun z => weightExp (θ*z))

theorem tiltedIncrement_lintegral {a θ : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂tiltedIncrement a θ) =
      (actionMGF a θ)⁻¹ * ∫⁻ z, weightExp (θ*z)*g z ∂incrementLaw a := by
  rw [tiltedIncrement, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  rfl

theorem tiltedIncrement_probability (a θ : ℝ) (hθ : θ < 1) :
    IsProbabilityMeasure (tiltedIncrement a θ) where
  measure_univ := by
    calc
      _ = ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂tiltedIncrement a θ := by simp
      _ = 1 := ?_
    rw [tiltedIncrement_lintegral measurable_const]
    simp only [mul_one]
    change (actionMGF a θ)⁻¹ * actionMGF a θ = 1
    exact ENNReal.inv_mul_cancel ((actionMGF_pos a θ hθ).ne') (actionMGF_ne_top a θ hθ)

/-- Change of measure in the direction needed by the normalized payoff:
all nonnegative observables are allowed, and no density of a sum is required. -/
theorem actionMeasure_lintegral_untwist {a θ : ℝ} (hθ : θ < 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂incrementLaw a) =
      actionMGF a θ * ∫⁻ z, weightExp (-θ*z)*g z ∂tiltedIncrement a θ := by
  rw [tiltedIncrement_lintegral (by fun_prop), ← mul_assoc,
    ENNReal.mul_inv_cancel ((actionMGF_pos a θ hθ).ne') (actionMGF_ne_top a θ hθ), one_mul]
  apply lintegral_congr
  intro z
  rw [← mul_assoc, weightExp_mul, show θ*z+-θ*z=0 by ring]
  simp [weightExp]

noncomputable def referencePayoff (a : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0∞
  | 0 => upperPayoffModel N
  | t+1 => fun x => ∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw a

theorem measurable_upperPayoffModel (N : ℕ) : Measurable (upperPayoffModel N) := by
  unfold upperPayoffModel
  exact ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) (by fun_prop))

@[fun_prop] theorem measurable_referencePayoff (a : ℝ) (N t : ℕ) :
    Measurable (referencePayoff a N t) := by
  induction t with
  | zero => exact measurable_upperPayoffModel N
  | succ t ih =>
    exact Measurable.lintegral_prod_right (ih.comp
      (measurable_fst.sub measurable_snd : Measurable (fun p : ℝ×ℝ => p.1-p.2)))

/-- Exact numerator of the centered terminal convolution H_t. It keeps the
factor h_N(θ) in the initial profile; this constant cancels from all ratios. -/
noncomputable def centeredWeightedPayoff (a θ : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0∞
  | 0 => fun x => weightExp (θ*x)*upperPayoffModel N x
  | t+1 => fun x => ∫⁻ z, centeredWeightedPayoff a θ N t (x+saddleMean a θ-z)
      ∂tiltedIncrement a θ

theorem measurable_centeredWeightedPayoff (a θ : ℝ) (N t : ℕ) (hθ : θ < 1) :
    Measurable (centeredWeightedPayoff a θ N t) := by
  letI := tiltedIncrement_probability a θ hθ
  induction t with
  | zero =>
    change Measurable (fun x : ℝ => weightExp (θ*x)*upperPayoffModel N x)
    exact (by fun_prop : Measurable (fun x : ℝ => weightExp (θ*x))).mul (measurable_upperPayoffModel N)
  | succ t ih =>
    exact Measurable.lintegral_prod_right (ih.comp
      ((measurable_fst.add_const (saddleMean a θ)).sub measurable_snd :
        Measurable (fun p : ℝ×ℝ => p.1+saddleMean a θ-p.2)))

#print axioms tiltedIncrement_probability
#print axioms actionMeasure_lintegral_untwist

theorem referencePayoff_centeredTilt (a θ : ℝ) (N t : ℕ) (hθ : θ < 1) (x : ℝ) :
    referencePayoff a N t x =
      actionMGF a θ ^ t * weightExp (-θ*x) *
      centeredWeightedPayoff a θ N t (x-(t:ℝ)*saddleMean a θ) := by
  induction t generalizing x with
  | zero =>
    simp only [referencePayoff, centeredWeightedPayoff, pow_zero, one_mul, Nat.cast_zero,
      zero_mul, sub_zero, ← mul_assoc, weightExp_mul]
    rw [show -θ*x+θ*x=0 by ring]
    simp [weightExp]
  | succ t ih =>
    change (∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw a) = _
    have hg : Measurable (fun z : ℝ => referencePayoff a N t (x-z)) :=
      (measurable_referencePayoff a N t).comp (by fun_prop)
    rw [actionMeasure_lintegral_untwist hθ hg]
    let Y := saddleMean a θ
    let q := actionMGF a θ ^ t * weightExp (-θ*x)
    let f := fun z : ℝ => centeredWeightedPayoff a θ N t (x-((t:ℝ)+1)*Y+Y-z)
    have hmf : Measurable f := (measurable_centeredWeightedPayoff a θ N t hθ).comp
      (by fun_prop)
    have hp (z : ℝ) : weightExp (-θ*z)*referencePayoff a N t (x-z) = q*f z := by
      rw [ih]
      unfold q f Y
      rw [show x - (((t:ℝ)+1)*saddleMean a θ) + saddleMean a θ-z =
        (x-z)-(t:ℝ)*saddleMean a θ by ring]
      rw [show -θ*(x-z) = -θ*x+θ*z by ring, ← weightExp_mul]
      -- Cancel the two compensating exponential factors.
      calc
        _ = (weightExp (-θ*z)*weightExp (θ*z))*
            (actionMGF a θ^t*weightExp (-θ*x)*
              centeredWeightedPayoff a θ N t (x-z-(t:ℝ)*saddleMean a θ)) := by ac_rfl
        _ = _ := by rw [weightExp_mul, show -θ*z+θ*z=0 by ring]; simp [weightExp]
    simp_rw [hp]
    rw [lintegral_const_mul q hmf, pow_succ']
    change actionMGF a θ * ((actionMGF a θ^t * weightExp (-θ*x)) *
      ∫⁻ z, f z ∂tiltedIncrement a θ) =
      actionMGF a θ * actionMGF a θ^t * weightExp (-θ*x) *
        (∫⁻ z, centeredWeightedPayoff a θ N t
          (x-((Nat.succ t:ℕ):ℝ)*saddleMean a θ+saddleMean a θ-z) ∂tiltedIncrement a θ)
    rw [Nat.cast_succ]
    unfold f Y
    ac_rfl

#print axioms referencePayoff_centeredTilt

/-- The exact unnormalized likelihood identity for an arbitrary current
action c and reference action a, keeping the actual finite payoff. -/
theorem mixedAction_payoff_likelihood (a c θ : ℝ) (N t : ℕ) (hθ : θ < 1)
    (x : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) =
      (actionMGF c θ * actionMGF a θ^t * weightExp (-θ*x)) *
        ∫⁻ z, centeredWeightedPayoff a θ N t
            (x-z-(t:ℝ)*saddleMean a θ)*F z ∂tiltedIncrement c θ := by
  have hm : Measurable (fun z : ℝ => referencePayoff a N t (x-z)*F z) :=
    ((measurable_referencePayoff a N t).comp (by fun_prop)).mul hF
  rw [actionMeasure_lintegral_untwist hθ hm]
  let A := actionMGF a θ^t*weightExp (-θ*x)
  let G := fun z : ℝ => centeredWeightedPayoff a θ N t
    (x-z-(t:ℝ)*saddleMean a θ)*F z
  have hG : Measurable G :=
    ((measurable_centeredWeightedPayoff a θ N t hθ).comp (by fun_prop)).mul hF
  have hp (z : ℝ) : weightExp (-θ*z)*(referencePayoff a N t (x-z)*F z) = A*G z := by
    rw [referencePayoff_centeredTilt a θ N t hθ]
    rw [show -θ*(x-z) = -θ*x+θ*z by ring, ← weightExp_mul]
    calc
      _ = (weightExp (-θ*z)*weightExp (θ*z))*(A*G z) := by unfold A G; ac_rfl
      _ = _ := by rw [weightExp_mul, show -θ*z+θ*z=0 by ring]; simp [weightExp]
  simp_rw [hp]
  rw [lintegral_const_mul A hG]
  unfold A G
  ac_rfl

theorem centeredPayoff_pos (a θ : ℝ) {N : ℕ} (t : ℕ) (hθ : θ < 1) (x : ℝ) :
    0 < centeredWeightedPayoff a θ N t x := by
  letI := tiltedIncrement_probability a θ hθ
  induction t generalizing x with
  | zero =>
    change 0 < weightExp (θ*x)*upperPayoffModel N x
    apply ENNReal.mul_pos_iff.mpr
    refine ⟨weightExp_pos _, ?_⟩
    unfold upperPayoffModel
    apply ENNReal.ofReal_pos.mpr
    split_ifs with hx
    · exact Real.exp_pos _
    · have hh : x/(N:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (by positivity)
      linarith
  | succ t ih =>
    change 0 < ∫⁻ z, centeredWeightedPayoff a θ N t (x+saddleMean a θ-z) ∂tiltedIncrement a θ
    have hm : Measurable (fun z : ℝ => centeredWeightedPayoff a θ N t (x+saddleMean a θ-z)) :=
      (measurable_centeredWeightedPayoff a θ N t hθ).comp (by fun_prop)
    rw [lintegral_pos_iff_support hm]
    rw [show Function.support (fun z => centeredWeightedPayoff a θ N t (x+saddleMean a θ-z)) =
      Set.univ by ext z; simp [Function.mem_support, (ih _).ne']]
    simp

theorem centeredPayoff_le (a θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    centeredWeightedPayoff a θ N t x ≤ ENNReal.ofReal (1+θ⁻¹) := by
  letI := tiltedIncrement_probability a θ hθ1
  induction t generalizing x with
  | zero =>
    change weightExp (θ*x)*upperPayoffModel N x ≤ _
    unfold upperPayoffModel weightExp
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    split_ifs with hx
    · rw [← Real.exp_add]
      have he := Real.exp_le_exp.mpr (show θ*x+ -x ≤ 0 by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hθ1.le) hx.le])
      rw [Real.exp_zero] at he
      linarith [inv_pos.mpr hθ0]
    · have hx0 : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt hx)
      have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hn0 : 0 < (N:ℝ) := by linarith
      have hd : (-x)/(N:ℝ) ≤ -x := (div_le_iff₀ hn0).mpr (by
        nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hn)])
      have e1 : Real.exp (θ*x) ≤ 1 := by
        have h := Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hθ0.le (le_of_not_gt hx))
        simpa using h
      have e2 : Real.exp (θ*x)*(-x) ≤ θ⁻¹ := by
        have h := Real.add_one_le_exp (-θ*x)
        have h' : θ*(-x) ≤ Real.exp (-θ*x) := by linarith
        have he := mul_le_mul_of_nonneg_left h' (Real.exp_pos (θ*x)).le
        rw [← Real.exp_add, show θ*x+-θ*x=0 by ring, Real.exp_zero] at he
        rw [← one_div]
        apply (le_div_iff₀ hθ0).2
        nlinarith only [he]
      have e3 := mul_le_mul_of_nonneg_left hd (Real.exp_pos (θ*x)).le
      rw [neg_div] at e3
      nlinarith only [e1,e2,e3]
  | succ t ih =>
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (1+θ⁻¹) ∂tiltedIncrement a θ :=
        lintegral_mono (fun z => ih (x+saddleMean a θ-z))
      _ = _ := by simp

#print axioms mixedAction_payoff_likelihood
#print axioms centeredPayoff_pos
#print axioms centeredPayoff_le

/-- R41 (8) as an exact equality of integrals against every nonnegative
test function, and the exact M_c/M_a factor of (10) for any alternate action.
The denominator is the literal reference payoff in dimension N. -/
theorem normalizedPayoffBridge (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    let y := saddleMean a θ
    let x := ((t+1:ℕ):ℝ)*y
    (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) /
      referencePayoff a N (t+1) x =
      (actionMGF c θ / actionMGF a θ) *
        ((∫⁻ z, centeredWeightedPayoff a θ N t (y-z)*F z ∂tiltedIncrement c θ) /
          centeredWeightedPayoff a θ N (t+1) 0) := by
  let y := saddleMean a θ
  let x := ((t+1:ℕ):ℝ)*y
  let P := actionMGF a θ^t*weightExp (-θ*x)
  let D := centeredWeightedPayoff a θ N (t+1) 0
  have hP0 : P ≠ 0 :=
    (ENNReal.mul_pos (pow_ne_zero _ (actionMGF_pos a θ hθ1).ne') (weightExp_pos _).ne').ne'
  have hP1 : P ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ1)) (weightExp_ne_top _)
  have hD0 : D ≠ 0 := (centeredPayoff_pos a θ (t+1) hθ1 0 (N:=N)).ne'
  have hD1 : D ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredPayoff_le a θ hN (t+1) hθ0 hθ1 0)
  have ha0 := (actionMGF_pos a θ hθ1).ne'
  have ha1 := actionMGF_ne_top a θ hθ1
  change (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) /
      referencePayoff a N (t+1) x =
      (actionMGF c θ / actionMGF a θ) *
        ((∫⁻ z, centeredWeightedPayoff a θ N t (y-z)*F z ∂tiltedIncrement c θ) / D)
  rw [mixedAction_payoff_likelihood a c θ N t hθ1 x hF,
    referencePayoff_centeredTilt a θ N (t+1) hθ1 x,
    show x-↑(t+1)*saddleMean a θ=0 by unfold x y; ring]
  have he (z : ℝ) : x-z-(t:ℝ)*saddleMean a θ=y-z := by
    unfold x y
    push_cast
    ring
  simp_rw [he]
  rw [pow_succ', mul_assoc (actionMGF a θ)]
  change (actionMGF c θ * actionMGF a θ^t * weightExp (-θ*x) * _) /
      (actionMGF a θ * P * D) = _
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero ha0 hP0)) (Or.inl (ENNReal.mul_ne_top ha1 hP1)),
    ENNReal.mul_inv (Or.inl ha0) (Or.inl ha1)]
  let J := ∫⁻ z, centeredWeightedPayoff a θ N t (y-z)*F z ∂tiltedIncrement c θ
  calc
    _ = (P*P⁻¹)*((actionMGF c θ * (actionMGF a θ)⁻¹)*(J*D⁻¹)) := by unfold P J; ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hP0 hP1, one_mul]

#print axioms normalizedPayoffBridge
end StrongMaximalEndpoint
