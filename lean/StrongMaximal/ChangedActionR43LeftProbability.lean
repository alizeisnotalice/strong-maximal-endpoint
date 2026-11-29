import StrongMaximal.ChangedActionR43FiniteAssembly

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

/-- The strict-left probability of the independent reference sum,
written recursively in the same residual coordinate as the terminal payoff. -/
noncomputable def R43_leftProbability (a : ℝ) : ℕ→ℝ→ℝ
  | 0 => fun x => if 0<x then 1 else 0
  | t+1 => fun x => ∫ z,R43_leftProbability a t (x-z) ∂incrementLaw a

theorem R43_leftProbability_data (a : ℝ) (t : ℕ) :
    Monotone (R43_leftProbability a t) ∧ ∀ x,0≤R43_leftProbability a t x ∧ R43_leftProbability a t x≤1 := by
  induction t with
  | zero =>
    constructor
    · intro x y hxy
      unfold R43_leftProbability
      split_ifs <;> linarith
    · intro x
      unfold R43_leftProbability
      split_ifs <;> norm_num
  | succ t ih =>
    have hInt (x : ℝ) : Integrable (fun z => R43_leftProbability a t (x-z)) (incrementLaw a) := by
      refine (integrable_const (1:ℝ)).mono'
        ((ih.1.measurable.comp (by fun_prop : Measurable (fun z : ℝ => x-z))).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (ih.2 _).1]; exact (ih.2 _).2
    constructor
    · intro x y hxy
      exact integral_mono (hInt x) (hInt y) (fun z => ih.1 (sub_le_sub_right hxy z))
    · intro x
      constructor
      · exact integral_nonneg fun z => (ih.2 _).1
      · have H := integral_mono (hInt x) (integrable_const (1:ℝ)) (fun z => (ih.2 (x-z)).2)
        simpa [R43_leftProbability] using H

theorem R43_leftProbability_integrable (a : ℝ) (t : ℕ) (x : ℝ) :
    Integrable (fun z => R43_leftProbability a t (x-z)) (incrementLaw a) := by
  have h := R43_leftProbability_data a t
  refine (integrable_const (1:ℝ)).mono'
    ((h.1.measurable.comp (by fun_prop : Measurable (fun z : ℝ => x-z))).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h.2 _).1]; exact (h.2 _).2

theorem R43_leftProbability_chernoff (a q : ℝ) (hq : 0≤q) (t : ℕ) (x : ℝ) :
    R43_leftProbability a t x≤Real.exp (q*x+(t:ℝ)*actionLogMGF a (-q)) := by
  have hq1 : -q<1 := by linarith
  have hI := R43_increment_exp_integrable a (-q) hq1
  have hM : ∫ z,Real.exp (-q*z) ∂incrementLaw a = Real.exp (actionLogMGF a (-q)) := by
    have hp := ENNReal.toReal_pos (actionMGF_pos a (-q) hq1).ne' (actionMGF_ne_top a (-q) hq1)
    change _=Real.exp (Real.log (actionMGF a (-q)).toReal)
    rw [Real.exp_log hp]
    unfold actionMGF weightExp
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => Real.exp_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _)]
  induction t generalizing x with
  | zero =>
    simp only [R43_leftProbability,Nat.cast_zero,zero_mul,add_zero]
    split_ifs with hx
    · exact Real.one_le_exp_iff.mpr (mul_nonneg hq hx.le)
    · exact Real.exp_nonneg _
  | succ t ih =>
    let C := Real.exp (q*x+(t:ℝ)*actionLogMGF a (-q))
    have e (z : ℝ) : Real.exp (q*(x-z)+(t:ℝ)*actionLogMGF a (-q))=C*Real.exp (-q*z) := by
      unfold C
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ∫ z,R43_leftProbability a t (x-z) ∂incrementLaw a := rfl
      _ ≤ ∫ z,C*Real.exp (-q*z) ∂incrementLaw a :=
        integral_mono (R43_leftProbability_integrable a t x) (hI.const_mul C)
          (fun z => (ih (x-z)).trans_eq (e z))
      _ = _ := by
        rw [integral_const_mul,hM,← Real.exp_add]
        push_cast
        congr 1
        ring

theorem R43_ref_toReal_integrable (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (N t : ℕ) (x : ℝ) :
    Integrable (fun z => (referencePayoff a N t (x-z)).toReal) (incrementLaw a) := by
  have hRef := R43_referencePayoff_le_rankSupersolution ha N (R43_leftOuter_initial μ N)
    (R43_leftOuter_rank_step μ hμ N) t
  let A := fun z : ℝ => (1-x/(N:ℝ)+(t:ℝ)*μ/N)+(1/(N:ℝ))*z
  let B := fun z : ℝ => R43_gammaBump N t (x-z)
  have hA : Integrable A (incrementLaw a) := (R43_integral_affine a _ _).1
  have hB : Integrable B (incrementLaw a) := R43_gammaBump_integrable N t x a ha
  have he (z : ℝ) : R43_leftOuterReal μ N t (x-z)=A z+B z := by
    unfold R43_leftOuterReal A B
    rw [sub_div]
    ring
  have hI : Integrable (fun z => R43_leftOuterReal μ N t (x-z)) (incrementLaw a) := by
    simp_rw [he]
    exact hA.add hB
  refine hI.mono' (((measurable_referencePayoff a N t).comp
    (by fun_prop : Measurable (fun z : ℝ => x-z))).ennreal_toReal.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRef (x-z))
    change _≤(ENNReal.ofReal (R43_leftOuterReal μ N t (x-z))).toReal at H
    rwa [ENNReal.toReal_ofReal (R43_leftOuter_nonneg μ (by linarith [Real.exp_pos (-μ)]) N t _)] at H

theorem R43_reference_affine_lower (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N : ℕ} (hN : 0<N) (t : ℕ) (x : ℝ) :
    1-x/(N:ℝ)+(t:ℝ)*actionMean a/N-R43_leftProbability a t x≤(referencePayoff a N t x).toReal := by
  induction t generalizing x with
  | zero =>
    simp only [referencePayoff,upperPayoffModel,R43_leftProbability,Nat.cast_zero,zero_mul,zero_div,add_zero]
    by_cases hx : 0<x
    · rw [ite_eq_left hx,ite_eq_left hx,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      have h := div_nonneg hx.le (Nat.cast_nonneg (α:=ℝ) N)
      linarith only [h,Real.exp_pos (-x)]
    · rw [ite_eq_right hx,ite_eq_right hx,ENNReal.toReal_ofReal
         (by linarith only [div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (Nat.cast_nonneg (α:=ℝ) N)])]
      ring_nf
      rfl
  | succ t ih =>
    let A := fun z : ℝ => (1-x/(N:ℝ)+(t:ℝ)*actionMean a/N)+(1/(N:ℝ))*z
    let B := fun z : ℝ => R43_leftProbability a t (x-z)
    have hA : Integrable A (incrementLaw a) := (R43_integral_affine a _ _).1
    have hB : Integrable B (incrementLaw a) := R43_leftProbability_integrable a t x
    have hR := R43_ref_toReal_integrable a μ ha hμ N t x
    have H := integral_mono (hA.sub hB) hR (fun z => by
      change A z-B z≤_
      exact (show A z-B z=1-(x-z)/(N:ℝ)+(t:ℝ)*actionMean a/N-R43_leftProbability a t (x-z)
        by unfold A B; rw [sub_div]; ring).trans_le (ih (x-z)))
    have e : (fun z => (referencePayoff a N t (x-z)).toReal) =
        fun z => (referencePayoff a N t (x-z)).toReal := rfl
    have hf (z : ℝ) : referencePayoff a N t (x-z)≠⊤ :=
      (R41_referencePayoff_finite_pos a (1/2) hN t (x-z) (by norm_num) (by norm_num)).2
    have hRight : (∫ z,(referencePayoff a N t (x-z)).toReal ∂incrementLaw a)=(referencePayoff a N (t+1) x).toReal := by
      have hEq := ofReal_integral_eq_lintegral_ofReal hR
        (Eventually.of_forall fun z => ENNReal.toReal_nonneg (a:=referencePayoff a N t (x-z)))
      simp_rw [ENNReal.ofReal_toReal (hf _)] at hEq
      change ENNReal.ofReal _ = referencePayoff a N (t+1) x at hEq
      have hEq' := congrArg ENNReal.toReal hEq
      simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)] using hEq'
    have hI : (∫ z,A z-B z ∂incrementLaw a)=(∫ z,A z ∂incrementLaw a)-
        R43_leftProbability a (t+1) x := integral_sub hA hB
    change (∫ z,A z-B z ∂incrementLaw a)≤_ at H
    have hMean : (∫ z,A z ∂incrementLaw a)=
        (1-x/(N:ℝ)+(t:ℝ)*actionMean a/N)+(1/(N:ℝ))*actionMean a :=
      (R43_integral_affine a _ _).2
    rw [hRight,hI,hMean] at H
    push_cast
    simp only [div_eq_mul_inv,one_mul,add_mul] at H ⊢
    linarith only [H]

#print axioms R43_leftProbability_chernoff
#print axioms R43_reference_affine_lower
end StrongMaximalEndpoint
