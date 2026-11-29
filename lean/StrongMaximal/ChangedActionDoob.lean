import StrongMaximal.ChangedActionAllPayoff

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def R41_doobEnvelope (z : ℝ) : ℝ :=
  if 0 ≤ z then 4*(R41_densityConst 0/R41_floorConst)*Real.exp (-(11/12:ℝ)*z) else 0

/-- R41 (11), formulated against every measurable nonnegative test F.
This is the actual payoff Doob law, with no restriction on c other than
nonnegativity. The constant is uniform in the finite terminal parameter. -/
theorem R41_equation11_actual (a c θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst ≤ ((p+3:ℕ):ℝ)*θ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    let t := p+3
    let x := ((t+1:ℕ):ℝ)*saddleMean a θ
    (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) /
      (∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) ≤
      ∫⁻ z, ENNReal.ofReal (R41_doobEnvelope z)*F z := by
  let t := p+3
  let y := saddleMean a θ
  let x := ((t+1:ℕ):ℝ)*y
  let D := centeredWeightedPayoff a θ N (t+1) 0
  let G := fun z => centeredWeightedPayoff a θ N t (y-z)
  let W := fun z => G z/D
  let Q := ∫⁻ z, W z ∂tiltedIncrement c θ
  let P := actionMGF c θ*actionMGF a θ^t*weightExp (-θ*x)
  let M := R41_densityConst 0/R41_floorConst
  have hθ1 : θ < 1 := by linarith
  have ha' : |a| ≤ 3 := by rwa [abs_of_nonneg ha]
  have hD0 : D ≠ 0 := (centeredPayoff_pos a θ (t+1) hθ1 0 (N:=N)).ne'
  have hD1 : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (centeredPayoff_le a θ hN (t+1) hθ0 hθ1 0)
  have hP0 : P ≠ 0 := mul_ne_zero
    (mul_ne_zero (actionMGF_pos c θ hθ1).ne' (pow_ne_zero _ (actionMGF_pos a θ hθ1).ne'))
    (weightExp_pos _).ne'
  have hP1 : P ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (actionMGF_ne_top c θ hθ1)
      (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ1))) (weightExp_ne_top _)
  have hG : Measurable G := (measurable_centeredWeightedPayoff a θ N t hθ1).comp
    (measurable_const.sub measurable_id)
  have hW : Measurable W := by
    unfold W
    simp_rw [div_eq_mul_inv]
    exact hG.mul measurable_const
  have hWfin (z : ℝ) : W z ≠ ⊤ := ENNReal.div_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredPayoff_le a θ hN t hθ0 hθ1 _)) hD0
  have hWbd (z : ℝ) : W z ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal (hWfin z)]
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (R41_actual_payoff_uniform a θ hN hp ha' hθ0 hθ hCut hSkew hErr hWidth _)
  have hT : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by dsimp [t]; omega)
  have hsmall : (48*R41_payoffConst*changedActionMomentConst)/((t:ℝ)*θ) ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hT hθ0)).mpr
    nlinarith only [hsize]
  have hE := (R41_all_action_normalized_payoff a c θ hN hp hθ0 hθ ha ha3 hc
    hCut hSkew hErr hWidth).trans hsmall
  have hmean : 1/2 ≤ Q.toReal := by
    have he := (abs_le.mp hE).1
    have hI : (∫ z, (W z).toReal ∂tiltedIncrement c θ) = Q.toReal :=
      integral_toReal hW.aemeasurable (Filter.Eventually.of_forall fun z => (lt_top_iff_ne_top.mpr (hWfin z)))
    change -(1/2:ℝ) ≤ (∫ z, (W z).toReal ∂tiltedIncrement c θ)-1 at he
    rw [hI] at he
    linarith
  have hQ0 : ENNReal.ofReal (1/2) ≤ Q :=
    (ENNReal.ofReal_le_ofReal hmean).trans ENNReal.ofReal_toReal_le
  have hQinv : Q⁻¹ ≤ 2 := by
    have h1 := ENNReal.inv_le_inv.mpr hQ0
    have hi : ENNReal.ofReal (1/2) = (2:ℝ≥0∞)⁻¹ := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simpa only [hi, inv_inv] using h1
  have he2 (z : ℝ) : x-z-(t:ℝ)*saddleMean a θ = y-z := by
    unfold x y
    push_cast
    ring
  have hG' (J : ℝ → ℝ≥0∞) (hJ : Measurable J) :
      (∫⁻ z, G z*J z ∂tiltedIncrement c θ) = D*(∫⁻ z, W z*J z ∂tiltedIncrement c θ) := by
    have hm : Measurable (fun z => W z*J z) := hW.mul hJ
    rw [← lintegral_const_mul D hm]
    apply lintegral_congr
    intro z
    unfold W
    rw [div_eq_mul_inv]
    calc
      _ = (D*D⁻¹)*(G z*J z) := by rw [ENNReal.mul_inv_cancel hD0 hD1, one_mul]
      _ = _ := by ac_rfl
  have hLik (J : ℝ → ℝ≥0∞) (hJ : Measurable J) :
      (∫⁻ z, referencePayoff a N t (x-z)*J z ∂incrementLaw c) =
        (P*D)*(∫⁻ z, W z*J z ∂tiltedIncrement c θ) := by
    rw [mixedAction_payoff_likelihood a c θ N t hθ1 x hJ]
    simp_rw [he2]
    change P*(∫⁻ z, G z*J z ∂tiltedIncrement c θ) = _
    rw [hG' J hJ]
    ac_rfl
  have h1 := hLik (fun _ => 1) measurable_const
  simp only [mul_one] at h1
  change (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) /
    (∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) ≤ _
  rw [hLik F hF,h1]
  change ((P*D)*(∫⁻ z, W z*F z ∂tiltedIncrement c θ))/((P*D)*Q) ≤ _
  simp only [div_eq_mul_inv]
  have hPD0 := mul_ne_zero hP0 hD0
  have hPD1 := ENNReal.mul_ne_top hP1 hD1
  rw [ENNReal.mul_inv (Or.inl hPD0) (Or.inl hPD1)]
  let J := ∫⁻ z, W z*F z ∂tiltedIncrement c θ
  rw [show (P*D)*J*((P*D)⁻¹*Q⁻¹) = ((P*D)*(P*D)⁻¹)*(J*Q⁻¹) by ac_rfl,
    ENNReal.mul_inv_cancel hPD0 hPD1,one_mul]
  have hWF : Measurable (fun z => W z*F z) := hW.mul hF
  calc
    _ ≤ J*2 := by gcongr
    _ = ∫⁻ z, W z*F z*2 ∂tiltedIncrement c θ := (lintegral_mul_const _ hWF).symm
    _ ≤ _ := by
      let f := tiltedActionDensityFormula (1-θ) c
      have hfmeas : Measurable (fun z => ENNReal.ofReal (f z)) :=
        ENNReal.measurable_ofReal.comp (tiltedActionDensityFormula_measurable (1-θ) c)
      have hWt : Measurable (fun z => W z*F z*(2:ℝ≥0∞)) := hWF.mul measurable_const
      rw [tiltedIncrement_with_actionDensity c θ hc hθ1]
      change (∫⁻ z, W z*F z*2 ∂volume.withDensity (fun z => ENNReal.ofReal (f z))) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul volume hfmeas hWt]
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (f z)*(W z*F z*2) ≤ ENNReal.ofReal (R41_doobEnvelope z)*F z
      have hf := tiltedActionDensityFormula_le_envelope θ c z hθ0.le hθ
      have hM : 0 ≤ M := by unfold M R41_densityConst; positivity [R41_floorConst_pos,Real.pi_pos]
      by_cases hz : 0 ≤ z
      · rw [ite_eq_left hz] at hf
        have hfe : ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2*Real.exp (-(11/12:ℝ)*z)) :=
          ENNReal.ofReal_le_ofReal hf
        calc
          _ = (ENNReal.ofReal (f z)*W z*2)*F z := by ac_rfl
          _ ≤ (ENNReal.ofReal (2*Real.exp (-(11/12:ℝ)*z))*ENNReal.ofReal M*2)*F z :=
            by gcongr <;> exact hWbd z
          _ = ENNReal.ofReal (R41_doobEnvelope z)*F z := by
            rw [R41_doobEnvelope,ite_eq_left hz,← ENNReal.ofReal_mul (by positivity)]
            rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by positivity)]
            congr 2
            change 2*Real.exp (-(11/12:ℝ)*z)*M*2 = _
            unfold M
            ring
      · simp [f,tiltedActionDensityFormula,R41_doobEnvelope,hz]

#print axioms R41_equation11_actual
end StrongMaximalEndpoint
