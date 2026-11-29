import StrongMaximal.ChangedActionPhaseDefect

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def R41_payoffDoob (a c : ℝ) (N t : ℕ) (x : ℝ) : Measure ℝ :=
  (incrementLaw c).withDensity (fun z =>
    referencePayoff a N t (x-z)/(∫⁻ u, referencePayoff a N t (x-u) ∂incrementLaw c))

theorem R41_payoffDoob_test (a c : ℝ) (N t : ℕ) (x : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂R41_payoffDoob a c N t x) =
      (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) /
        (∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) := by
  let G := fun z => referencePayoff a N t (x-z)
  let J := ∫⁻ u, G u ∂incrementLaw c
  have hG : Measurable G := (measurable_referencePayoff a N t).comp (by fun_prop)
  have hW : Measurable (fun z => G z/J) := by
    simp_rw [div_eq_mul_inv]
    exact hG.mul measurable_const
  change (∫⁻ z, F z ∂(incrementLaw c).withDensity (fun z => G z/J)) = _
  rw [lintegral_withDensity_eq_lintegral_mul (incrementLaw c) hW hF]
  change (∫⁻ z, (G z/J)*F z ∂incrementLaw c) = (∫⁻ z, G z*F z ∂incrementLaw c)/J
  simp only [div_eq_mul_inv]
  have hGF : Measurable (fun z => G z*F z) := hG.mul hF
  rw [← lintegral_mul_const _ hGF]
  apply lintegral_congr
  intro z
  ac_rfl

theorem R41_payoffDoob_probability (a c θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (x : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1) :
    IsProbabilityMeasure (R41_payoffDoob a c N t x) := by
  let G := fun z => referencePayoff a N t (x-z)
  let J := ∫⁻ u, G u ∂incrementLaw c
  have hG : Measurable G := (measurable_referencePayoff a N t).comp (by fun_prop)
  have hpt (z : ℝ) : G z ≠ 0 := by
    unfold G
    rw [referencePayoff_centeredTilt a θ N t hθ]
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ hθ).ne')
      (weightExp_pos _).ne')
    exact (centeredPayoff_pos a θ t hθ _ (N:=N)).ne'
  have hJ0 : J ≠ 0 := by
    apply ne_of_gt
    apply (lintegral_pos_iff_support hG).2
    have h : Function.support G = Set.univ := by
      ext z; simp [Function.mem_support,hpt z]
    rw [h,measure_univ]
    exact zero_lt_one
  have hJ1 : J ≠ ⊤ := by
    letI := tiltedIncrement_probability c θ hθ
    have hl := mixedAction_payoff_likelihood a c θ N t hθ x
      (F := fun _ => 1) measurable_const
    simp only [mul_one] at hl
    change J = _ at hl
    rw [hl]
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (actionMGF_ne_top c θ hθ)
      (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ))) (weightExp_ne_top _))
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (1+θ⁻¹)) ENNReal.ofReal_ne_top
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (1+θ⁻¹) ∂tiltedIncrement c θ :=
        lintegral_mono (fun _ => centeredPayoff_le a θ hN t hθ0 hθ _)
      _ = _ := by simp
  constructor
  have hg := R41_payoffDoob_test a c N t x (F:=fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul,mul_one] at hg
  exact hg.trans (ENNReal.div_self hJ0 hJ1)

#print axioms R41_payoffDoob_test
#print axioms R41_payoffDoob_probability

/-- Measure-level form of Eq. (14) for the true payoff Doob law, with the
actual phase oscillation and measurability obligations kept explicit. -/
theorem R41_phase_log_defect_actual_law (a c θ A B ell : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst ≤ ((p+3:ℕ):ℝ)*θ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hell : 0 < ell)
    (hShort : A*θ^2 ≤ 1/6) (hLong : B*θ^2 ≤ ((11/12:ℝ)*ell)/2)
    (f : ℝ → ℝ) (b : ℝ) (hF : Measurable f) :
    let t := p+3
    let x := ((t+1:ℕ):ℝ)*saddleMean a θ
    let νlaw := R41_payoffDoob a c N t x
    (∀ z, 0 ≤ z → z ≤ ell*(t:ℝ)*θ → |f z-b| ≤ A*θ^2*(1+z)) →
    (∀ z, 0 ≤ z → |f z-b| ≤ B*(t:ℝ)*θ^3) →
    Real.log (∫ z, Real.exp (f z) ∂νlaw) - ∫ z, f z ∂νlaw ≤
      ((4*(R41_densityConst 0/R41_floorConst))*
        (A^2*changedActionMomentConst*Real.exp (1/6)+(6/11)*B^2*(8/((11/12:ℝ)*ell)^2)))*θ^4 := by
  let t := p+3
  let x := ((t+1:ℕ):ℝ)*saddleMean a θ
  let νlaw := R41_payoffDoob a c N t x
  let C := 4*(R41_densityConst 0/R41_floorConst)
  let S := Iio (0:ℝ)
  have hC : 0 ≤ C := by
    unfold C R41_densityConst
    positivity [Real.pi_pos, R41_floorConst_pos]
  have hθ1 : θ < 1 := by linarith
  letI := R41_payoffDoob_probability a c θ hN t x hθ0 hθ1
  have hDom (F : ℝ → ℝ≥0∞) (hF' : Measurable F) : (∫⁻ z, F z ∂νlaw) ≤
      ∫⁻ z, ENNReal.ofReal (if 0 ≤ z then C*Real.exp (-(11/12:ℝ)*z) else 0)*F z := by
    rw [R41_payoffDoob_test a c N t x hF']
    exact R41_equation11_actual a c θ hN hp hθ0 hθ ha ha3 hc hCut hSkew hErr hWidth hsize hF'
  have hS : MeasurableSet S := measurableSet_Iio
  have hI : Measurable (S.indicator (fun _ : ℝ => (1:ℝ≥0∞))) :=
    measurable_const.indicator hS
  have hzero : νlaw S = 0 := by
    have hs := hDom _ hI
    rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ] at hs
    apply le_antisymm _ (show (0:ℝ≥0∞) ≤ νlaw S from bot_le)
    have hf (z : ℝ) : ENNReal.ofReal (if 0 ≤ z then C*Real.exp (-(11/12:ℝ)*z) else 0)*
        S.indicator (fun _ => (1:ℝ≥0∞)) z = 0 := by
      by_cases hz : 0 ≤ z
      · have hn : z ∉ S := not_lt_of_ge hz
        rw [indicator_of_notMem hn, mul_zero]
      · simp [hz]
    simpa only [hf,lintegral_zero] using hs
  have hAE : ∀ᵐ z ∂νlaw, 0 ≤ z := by
    rw [ae_iff]
    simpa [S, Set.Iio, not_le] using hzero
  dsimp only
  intro hLocal hGlobal
  have hfg : Integrable f νlaw := by
    refine (integrable_const (B*(t:ℝ)*θ^3+|b|)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hAE] with z hz
    rw [Real.norm_eq_abs]
    have h := abs_add_le (f z-b) b
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hGlobal z hz) le_rfl)
  have hExp : Integrable (fun z => Real.exp (f z-b)) νlaw := by
    have hm : Measurable (fun z => Real.exp (f z-b)) :=
      Real.continuous_exp.measurable.comp (hF.sub measurable_const)
    refine (integrable_const (Real.exp (B*(t:ℝ)*θ^3))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hAE] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hGlobal z hz))
  exact R41_phase_log_defect_bound νlaw C (t:ℝ) θ A B ell hC (Nat.cast_nonneg _)
    hθ0.le hA hB hell hShort hLong hDom f b hF hfg hExp hLocal hGlobal

#print axioms R41_phase_log_defect_actual_law
end StrongMaximalEndpoint
