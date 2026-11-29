import StrongMaximal.TiltedHigherWeight

namespace StrongMaximalEndpoint
open MeasureTheory Set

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

private theorem tiltedOrderReference_tail (a θ u L : ℝ) {n : ℕ} (j : ℕ)
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hL : 0 ≤ L) (hu : L ≤ |u|) :
    |u|^j * ‖(Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖ ≤
      Real.exp (-L^2/4)*(|u|^j*Real.exp (-u^2/4)+8*(|u|^(j+3)*Real.exp (-u^2/4))) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hs0 : 0 < Real.sqrt (n:ℝ) := by linarith
  have hk := tiltedCubicPhase_norm_le a θ u hn ha hθ0 hθ
  have hκ : ‖tiltedCubicPhase a θ n u‖ ≤ 8*|u|^3 := by
    have h : |u|^3/Real.sqrt (n:ℝ) ≤ |u|^3 :=
      (div_le_iff₀ hs0).2 (by nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg u) 3) (sub_nonneg.mpr hs)])
    linarith only [hk,h,pow_nonneg (abs_nonneg u) 3]
  have hg : ‖1+tiltedCubicPhase a θ n u‖ ≤ 1+8*|u|^3 :=
    (norm_add_le _ _).trans (by simpa using add_le_add (le_refl (1:ℝ)) hκ)
  have hsq := pow_le_pow_left₀ hL hu 2
  rw [sq_abs] at hsq
  have he : Real.exp (-u^2/2) ≤ Real.exp (-L^2/4)*Real.exp (-u^2/4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hsq])
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ |u|^j*((Real.exp (-L^2/4)*Real.exp (-u^2/4))*(1+8*|u|^3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul he hg (norm_nonneg _) (by positivity))
        (pow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [pow_add |u| j 3]; ring

noncomputable def tiltedOrderBudget (a θ : ℝ) (m j : ℕ) : ℝ :=
  let n := m+(j+2)
  let s := tiltedStandardDeviation a θ n
  let L := numericTiltedCutoff n
  ((2122:ℝ)*gaussianPowerMoment (1/2) (j+4)+(1849/36:ℝ)*gaussianPowerMoment (1/2) (j+6))/(n:ℝ)+
    Real.exp (-L^2/104)*gaussianPowerMoment (1/104) j +
    Real.exp (-L^2/4)*(gaussianPowerMoment (1/4) j+8*gaussianPowerMoment (1/4) (j+3))+
    2*(1/Real.sqrt 2)^m*s^(j+1)

set_option maxHeartbeats 300000 in
/-- Whole-line tilted relative Fourier comparison at any polynomial weight.
In particular j=2,3,4 gives all remaining spatial derivative budgets. -/
theorem tiltedOrderError_whole_line (a θ : ℝ) (m j : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    Integrable (tiltedOrderError a θ (m+(j+2)) j) ∧
    (∫ u, tiltedOrderError a θ (m+(j+2)) j u) ≤ tiltedOrderBudget a θ m j := by
  let n := m+(j+2)
  let s := tiltedStandardDeviation a θ n
  let L := numericTiltedCutoff n
  let C : Set ℝ := {u | |u| ≤ L}
  let D : Set ℝ := {u | s < |u|}
  let g := fun (b : ℝ) (k : ℕ) (u : ℝ) => |u|^k*Real.exp (-b*u^2)
  let A := fun u : ℝ => (2122/(n:ℝ))*g (1/2) (j+4) u +
    ((1849/36)/(n:ℝ))*g (1/2) (j+6) u
  let B := fun u : ℝ => Real.exp (-L^2/104)*g (1/104) j u
  let E := fun u : ℝ => Real.exp (-L^2/4)*(g (1/4) j u+8*g (1/4) (j+3) u)
  let q := (1/Real.sqrt 2)^m*s^(j+2)
  let H := fun u : ℝ => q*D.indicator (fun x => |x|^(-2:ℝ)) u
  let G := fun u : ℝ => A u+B u+E u+H u
  let F := tiltedOrderError a θ n j
  have hn : 0 < n := by unfold n; omega
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ1
  have hL : 0 ≤ L := by unfold L numericTiltedCutoff; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hgi (b : ℝ) (k : ℕ) (hb : 0 < b) : Integrable (g b k) :=
    integrable_abs_pow_gaussian_at k hb
  have hA1 : Integrable (fun u => (2122/(n:ℝ))*g (1/2) (j+4) u) :=
    (hgi (1/2) (j+4) (by norm_num)).const_mul _
  have hA2 : Integrable (fun u => ((1849/36)/(n:ℝ))*g (1/2) (j+6) u) :=
    (hgi (1/2) (j+6) (by norm_num)).const_mul _
  have hA : Integrable A := hA1.add hA2
  have hB : Integrable B := (hgi (1/104) j (by norm_num)).const_mul _
  have hE1 : Integrable (g (1/4) j) := hgi _ _ (by norm_num)
  have hE2 : Integrable (fun u => 8*g (1/4) (j+3) u) :=
    (hgi (1/4) (j+3) (by norm_num)).const_mul _
  have hE : Integrable E := (hE1.add hE2).const_mul _
  obtain ⟨hH0,hintH⟩ := absInvSquare_tail s hs
  have hH : Integrable H := hH0.const_mul _
  have hAB : Integrable (fun u => A u+B u) := hA.add hB
  have hABE : Integrable (fun u => A u+B u+E u) := hAB.add hE
  have hG : Integrable G := hABE.add hH
  have hA0 (u : ℝ) : 0 ≤ A u := by unfold A g; positivity
  have hB0 (u : ℝ) : 0 ≤ B u := by unfold B g; positivity
  have hE0 (u : ℝ) : 0 ≤ E u := by unfold E g; positivity
  have hH1 (u : ℝ) : 0 ≤ H u := by
    unfold H
    exact mul_nonneg hq (by
      by_cases h : u ∈ D
      · rw [indicator_of_mem h]; positivity
      · rw [indicator_of_notMem h])
  have hpt (u : ℝ) : F u ≤ G u := by
    by_cases hC : u ∈ C
    · have Hu := tiltedFourierError_numeric a θ u hn ha hθ0 hθ (tilted_growing_band_subset n hn hC)
      have Hc : F u ≤ A u := by
        unfold F tiltedOrderError
        exact (mul_le_mul_of_nonneg_left Hu (pow_nonneg (abs_nonneg _) _)).trans_eq
          (by unfold A g; rw [pow_add |u| j 4,pow_add |u| j 6]; ring_nf)
      unfold G
      linarith only [Hc,hB0 u,hE0 u,hH1 u]
    · have hLu : L ≤ |u| := (lt_of_not_ge hC).le
      have Href0 := tiltedOrderReference_tail a θ u L j hn ha hθ0 hθ hL hLu
      have Href : |u|^j * ‖(Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖ ≤ E u := by
        unfold E g
        rw [show -(1/4:ℝ)*u^2 = -u^2/4 by ring]
        exact Href0
      have H0 : F u ≤ |u|^j*‖charFun (standardizedTiltedSum a θ n) u‖+E u := by
        unfold F tiltedOrderError tiltedFourierError
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (abs_nonneg _) _)).trans (by
          rw [mul_add]; exact add_le_add (le_refl _) Href)
      by_cases hh : u ∈ D
      · have H1 : |u|^j*‖charFun (standardizedTiltedSum a θ n) u‖ ≤ H u := by
          unfold H; rw [indicator_of_mem hh]
          exact tiltedOrderActual_outer a θ u m j hθ0 hθ1 hh
        unfold G
        linarith only [H0,H1,hA0 u,hB0 u]
      · have hu : |u| ≤ s := le_of_not_gt hh
        have H1 : |u|^j*‖charFun (standardizedTiltedSum a θ n) u‖ ≤ B u := by
          have H := tiltedOrderActual_mid a θ u j hn ha hθ0 hθ hL hLu hu
          unfold B g
          rw [show -(1/104:ℝ)*u^2 = -u^2/104 by ring]
          exact H
        unfold G
        linarith only [H0,H1,hA0 u,hH1 u]
  have hfM : Measurable F := by
    unfold F tiltedOrderError
    exact (by fun_prop : Measurable (fun u : ℝ => |u|^j)).mul
      (measurable_tiltedFourierError a θ n hθ1)
  have hfI : Integrable F := hG.mono' hfM.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (by unfold F tiltedOrderError tiltedFourierError; positivity)]
    exact hpt u)
  refine ⟨hfI, (integral_mono hfI hG hpt).trans_eq ?_⟩
  unfold G
  rw [integral_add hABE hH, integral_add hAB hE, integral_add hA hB]
  have hAEval : (∫ u, A u) =
      (2122*gaussianPowerMoment (1/2) (j+4)+(1849/36:ℝ)*gaussianPowerMoment (1/2) (j+6))/(n:ℝ) := by
    unfold A
    rw [integral_add hA1 hA2,integral_const_mul,integral_const_mul]
    unfold gaussianPowerMoment g
    ring
  have hBEval : (∫ u, B u) = Real.exp (-L^2/104)*gaussianPowerMoment (1/104) j := by
    unfold B gaussianPowerMoment g
    rw [integral_const_mul]
  have hEEval : (∫ u, E u) = Real.exp (-L^2/4)*(gaussianPowerMoment (1/4) j+
      8*gaussianPowerMoment (1/4) (j+3)) := by
    unfold E
    rw [integral_const_mul,integral_add hE1 hE2,integral_const_mul]
    rfl
  have hHEval : (∫ u, H u) = 2*(1/Real.sqrt 2)^m*s^(j+1) := by
    unfold H
    rw [integral_const_mul,hintH]
    unfold q
    rw [show j+2=j+1+1 by omega,pow_succ]
    field_simp [hs.ne']
  rw [hAEval,hBEval,hEEval,hHEval]
  rfl

#print axioms tiltedOrderError_whole_line
end StrongMaximalEndpoint
