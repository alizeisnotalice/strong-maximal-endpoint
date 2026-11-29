import StrongMaximal.ChangedActionDoobMomentRates

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R41_Doob_weight_integrable (a c θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst≤((p+3:ℕ):ℝ)*θ) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let ν := R41_payoffDoob a c N t r
    let E := fun z : ℝ => Real.exp (z/4)
    Integrable E ν ∧ (∫ z,E z ∂ν) ≤ 16*(R41_densityConst 0/R41_floorConst) := by
  intro t r ν E
  let M := 4*(R41_densityConst 0/R41_floorConst)
  let W := changedActionDecay
  have hE : Measurable E := by unfold E; fun_prop
  have hM : 0≤M := by unfold M R41_densityConst; positivity [R41_floorConst_pos]
  have hW0 (z : ℝ) : 0≤W z := by unfold W changedActionDecay; split_ifs <;> positivity
  have hW : Measurable W := by
    unfold W changedActionDecay
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hWi : Integrable W := by
    change Integrable ((Ici (0:ℝ)).indicator (fun z => Real.exp (-(1/4:ℝ)*z)))
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (integrableOn_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num) 0)
  have hWint : (∫ z,W z)=4 := by
    change (∫ z,(Ici (0:ℝ)).indicator (fun x => Real.exp (-(1/4:ℝ)*x)) z)=4
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num)]
    norm_num
  have hTest := R41_payoffDoob_test a c N t r hE.ennreal_ofReal
  have hDom := R41_equation11_actual a c θ hN hp hθ hθ1 ha0 ha hc hCut hSkew hErr hWidth hsize hE.ennreal_ofReal
  have hL : (∫⁻ z, ENNReal.ofReal (E z) ∂ν) ≤ ENNReal.ofReal (M*4) := by
    have h := hTest.trans_le hDom
    refine h.trans ?_
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (M*W z) := by
        apply lintegral_mono
        intro z
        dsimp only
        unfold R41_doobEnvelope
        by_cases hz : 0≤z
        · rw [if_pos hz,← ENNReal.ofReal_mul (mul_nonneg hM (Real.exp_pos _).le)]
          apply ENNReal.ofReal_le_ofReal
          change M*Real.exp (-(11/12:ℝ)*z)*Real.exp (z/4) ≤ M*W z
          rw [mul_assoc,← Real.exp_add]
          unfold W changedActionDecay
          rw [if_pos hz]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM
        · simp [hz,W,changedActionDecay]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hWi.const_mul M)
          (Eventually.of_forall fun z => mul_nonneg hM (hW0 z)),integral_const_mul,hWint]
  have hEI : Integrable E ν := by
    refine ⟨hE.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀ z, ‖E z‖=E z from fun z => Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hEI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hEI (Eventually.of_forall fun z => (Real.exp_pos _).le)] at hL
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun z => (Real.exp_pos _).le)),ENNReal.toReal_ofReal (by positivity)] at h
  exact h.trans_eq (by unfold M; ring)

#print axioms R41_Doob_weight_integrable
end StrongMaximalEndpoint
