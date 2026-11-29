import StrongMaximal.TiltedHigherDerivatives

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

private theorem absInvSquare_tail (s : ℝ) (hs : 0 < s) :
    let f := fun u : ℝ => |u|^(-2:ℝ)
    let D := {u : ℝ | s < |u|}
    Integrable (D.indicator f) ∧ (∫ u, D.indicator f u) = 2/s := by
  let f := fun u : ℝ => |u|^(-2:ℝ)
  let D := {u : ℝ | s < |u|}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop : Measurable (fun u : ℝ => |u|))
  have hpos' := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hs
  have hpos : IntegrableOn f (Ioi s) := by
    refine hpos'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    unfold f
    rw [abs_of_pos (hs.trans hx)]
  have hneg : IntegrableOn f (Iio (-s)) := by
    rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_neg, f, abs_neg] using hpos
  have hpartition : D = Iio (-s) ∪ Ioi s := by
    ext u
    simp only [D,mem_setOf_eq,mem_union,mem_Iio,mem_Ioi]
    rw [lt_abs]
    constructor
    · intro h; rcases h with h|h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · intro h; rcases h with h|h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hneg' : (∫ u in Iio (-s), f u) = (∫ u in Ioi s, f u) := by
    calc
      _ = ∫ u in Iic (-s), f u := integral_Iic_eq_integral_Iio.symm
      _ = ∫ u in Ioi s, f (-u) := (integral_comp_neg_Ioi s f).symm
      _ = _ := by simp only [f,abs_neg]
  have hposEval : (∫ u in Ioi s, f u) = s⁻¹ := by
    unfold f
    calc
      _ = ∫ u in Ioi s, u^(-2:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        change |u|^(-2:ℝ) = u^(-2:ℝ)
        rw [abs_of_pos (hs.trans hu)]
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hs,
          show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
        ring
  refine ⟨?_,?_⟩
  · apply IntegrableOn.integrable_indicator _ hD
    rw [hpartition]
    exact hneg.union hpos
  · have hd : Disjoint (Iio (-s)) (Ioi s) := by
      apply disjoint_left.2
      intro u hu hv
      have hu' : u < -s := hu
      have hv' : s < u := hv
      linarith
    rw [integral_indicator hD,hpartition,setIntegral_union hd measurableSet_Ioi hneg hpos,
      hneg', hposEval]
    ring


noncomputable def actualTiltedOrderSpectrum (a θ : ℝ) (n j : ℕ) (u : ℝ) : ℝ :=
   |u|^j * ‖charFun (standardizedTiltedSum a θ n) u‖

noncomputable def actualTiltedOrderBudget (a θ : ℝ) (m j : ℕ) : ℝ :=
  gaussianPowerMoment (1/104) j +
    2*(1/Real.sqrt 2)^m*(tiltedStandardDeviation a θ (m+(j+2)))^(j+1)

theorem actualTiltedOrderSpectrum_bound (a θ : ℝ) (m j : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    Integrable (actualTiltedOrderSpectrum a θ (m+(j+2)) j) ∧
      (∫ u, actualTiltedOrderSpectrum a θ (m+(j+2)) j u) ≤ actualTiltedOrderBudget a θ m j := by
  let n := m+(j+2)
  let s := tiltedStandardDeviation a θ n
  let H := fun u : ℝ => |u|^j*Real.exp (-(1/104)*u^2)
  let D := {u : ℝ | s < |u|}
  let T := fun u : ℝ => D.indicator (fun z : ℝ => |z|^(-2:ℝ)) u
  let C := (1/Real.sqrt 2)^m*s^(j+2)
  have hn : 0 < n := by unfold n; omega
  have hθ' : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ'
  have hC : 0 ≤ C := by unfold C; positivity
  have hI : Integrable H := integrable_abs_pow_gaussian_at j (by norm_num)
  obtain ⟨hT,hTval⟩ := absInvSquare_tail s hs
  have hDom (u : ℝ) : actualTiltedOrderSpectrum a θ n j u ≤ H u+C*T u := by
    by_cases hu : s < |u|
    · have h := tiltedOrderActual_outer a θ u m j hθ0 hθ' hu
      unfold T
      rw [indicator_of_mem (show u ∈ D from hu)]
      exact h.trans (le_add_of_nonneg_left (by unfold H; positivity))
    · have h := tiltedOrderActual_mid a θ u j hn ha hθ0 hθ (L:=0) le_rfl (abs_nonneg _) (le_of_not_gt hu)
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, neg_zero,Real.exp_zero,one_mul] at h
      unfold T
      rw [indicator_of_notMem (show u ∉ D from hu), mul_zero,add_zero]
      change |u|^j * ‖charFun (standardizedTiltedSum a θ n) u‖ ≤ H u
      unfold H
      rw [show -(1/104:ℝ)*u^2 = -u^2/104 by ring]
      exact h
  have hMeas : Measurable (actualTiltedOrderSpectrum a θ n j) := by
    letI := standardizedTiltedSum_probability a θ n hθ'
    unfold actualTiltedOrderSpectrum
    exact (by fun_prop : Measurable (fun u : ℝ => |u|^j)).mul (continuous_charFun (μ:=standardizedTiltedSum a θ n)).norm.measurable
  have hPos (u : ℝ) : 0 ≤ actualTiltedOrderSpectrum a θ n j u := by unfold actualTiltedOrderSpectrum; positivity
  have hTot := hI.add (hT.const_mul C)
  have hSpec : Integrable (actualTiltedOrderSpectrum a θ n j) := hTot.mono'
    hMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (hPos u)]; exact hDom u)
  refine ⟨hSpec,(integral_mono hSpec hTot hDom).trans_eq ?_⟩
  change (∫ u, H u+C*T u) = _
  rw [integral_add hI (hT.const_mul C),integral_const_mul, hTval]
  unfold H C actualTiltedOrderBudget gaussianPowerMoment
  rw [pow_succ s (j+1)]
  field_simp [hs.ne']
  ring

set_option maxHeartbeats 400000 in
theorem actualTiltedStandardizedDensity_higher_bound (a θ : ℝ) (p j : ℕ)
    (hj : j+2 ≤ p+3) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let f := actualTiltedStandardizedDensity a θ (p+2)
    ContDiff ℝ j f ∧ ∀ x, |iteratedDeriv j f x| ≤ actualTiltedOrderBudget a θ (n-(j+2)) j/(2*Real.pi) := by
  let n := p+3
  let f := actualTiltedStandardizedDensity a θ (p+2)
  let c := -2*Real.pi
  let F := 𝓕 (fun x : ℝ => (f x:ℂ))
  have hθ1 : θ < 1 := by linarith
  have hk : 0 < p+2 := by omega
  have hf : Integrable f := actualTiltedStandardizedDensity_integrable a θ hk hθ1
  have hfc : Continuous f := actualTiltedStandardizedDensity_continuous a θ hk
  have hFour (u : ℝ) : ‖F u‖ = ‖charFun (standardizedTiltedSum a θ n) (c*u)‖ := by
    rw [show F u = 𝓕 (fun x : ℝ => (actualTiltedStandardizedDensity a θ (p+2) x : ℂ)) u from rfl]
    rw [actualTiltedStandardizedDensity_fourier a θ hk hθ1]
  have hc : c ≠ 0 := by unfold c; linarith [Real.pi_pos]
  have hcp : 0 < |c| := abs_pos.2 hc
  have hcp' : |c| = 2*Real.pi := by unfold c; rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
  have hres (k : ℕ) (hjk : k ≤ j) :
      Integrable (actualTiltedOrderSpectrum a θ n k) ∧
      (∫ u, actualTiltedOrderSpectrum a θ n k u) ≤ actualTiltedOrderBudget a θ (n-(k+2)) k := by
    have h := actualTiltedOrderSpectrum_bound a θ (n-(k+2)) k ha hθ0 hθ
    have he : n-(k+2)+(k+2)=n := by unfold n; omega
    rwa [he] at h
  have hfscale (k : ℕ) (u : ℝ) :
      |u|^k * ‖F u‖ = (|c|^k)⁻¹ * actualTiltedOrderSpectrum a θ n k (c*u) := by
    have hcq : |c|^k ≠ 0 := pow_ne_zero _ hcp.ne'
    rw [hFour]
    let z := ‖charFun (standardizedTiltedSum a θ n) (c*u)‖
    change |u|^k*z = (|c|^k)⁻¹*(|c*u|^k*z)
    rw [abs_mul c u,mul_pow]
    calc
      _ = ((|c|^k)⁻¹*|c|^k)*(|u|^k*z) := by rw [inv_mul_cancel₀ hcq,one_mul]
      _ = _ := by simp only [mul_assoc]
  have hFW (k : ℕ) (hjk : k ≤ j) : Integrable (fun u : ℝ => |u|^k * ‖F u‖) := by
    simp_rw [hfscale]
    exact ((hres k hjk).1.comp_mul_left' hc).const_mul _
  obtain ⟨hC,hbound⟩ := real_iterated_bound_of_fourier_weights hfc hf j hFW
  refine ⟨hC,?_⟩
  intro x
  have hb := hbound x
  change |iteratedDeriv j f x| ≤ (2*Real.pi)^j*(∫ u, |u|^j * ‖F u‖) at hb
  refine hb.trans ?_
  simp_rw [hfscale]
  rw [integral_const_mul, Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,hcp']
  have heq (gI : ℝ) : (2*Real.pi)^j * (((2*Real.pi)^j)⁻¹ * ((2*Real.pi)⁻¹*gI)) =
      gI/(2*Real.pi) := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity : 2*Real.pi ≠ 0)),one_mul]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (hres j le_rfl).2 (by positivity)

theorem actualCenteredTiltedDensity_higher_bound (a θ : ℝ) (p j : ℕ)
    (hj : j+2 ≤ p+3) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let s := tiltedStandardDeviation a θ n
    let f := actualCenteredTiltedDensity a θ (p+2)
    ContDiff ℝ j f ∧ ∀ x,
      |iteratedDeriv j f x| ≤ actualTiltedOrderBudget a θ (n-(j+2)) j/(2*Real.pi*s^(j+1)) := by
  let n := p+3
  let s := tiltedStandardDeviation a θ n
  let f := actualTiltedStandardizedDensity a θ (p+2)
  let g := actualCenteredTiltedDensity a θ (p+2)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  obtain ⟨hf,hb⟩ := actualTiltedStandardizedDensity_higher_bound a θ p j hj ha hθ0 hθ
  have hFc : ContDiff ℝ j (fun x : ℝ => f (s⁻¹*x)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have he : g = fun x : ℝ => s⁻¹*f (s⁻¹*x) := by
    funext x
    unfold g actualCenteredTiltedDensity f
    change s⁻¹*actualTiltedStandardizedDensity a θ (p+2) (x/s) = _
    rw [show x/s=s⁻¹*x by ring]
  change ContDiff ℝ j g ∧ ∀ x, |iteratedDeriv j g x| ≤ _
  refine ⟨by rw [he]; exact contDiff_const.mul hFc,?_⟩
  intro x
  rw [he, iteratedDeriv_const_mul _ hFc.contDiffAt, iteratedDeriv_comp_const_mul hf,
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg (pow_nonneg (inv_pos.mpr hs).le _)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb (s⁻¹*x))
      (pow_nonneg (inv_pos.mpr hs).le j)) (inv_pos.mpr hs).le
  refine h.trans_eq ?_
  let K := actualTiltedOrderBudget a θ (n-(j+2)) j
  change s⁻¹*(s⁻¹^j*(K/(2*Real.pi))) = K/(2*Real.pi*s^(j+1))
  rw [inv_pow, pow_succ]
  field_simp [hs.ne', Real.pi_ne_zero]


#print axioms actualTiltedOrderSpectrum_bound
#print axioms actualCenteredTiltedDensity_higher_bound
end StrongMaximalEndpoint
