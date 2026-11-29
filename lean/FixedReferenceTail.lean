import FixedFarStandardized

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

noncomputable def referenceWeighted (k u : ℝ) : ℝ := ‖edgeCharacteristic k u‖/|u|

theorem referenceWeighted_nonnegative (k u : ℝ) : 0 ≤ referenceWeighted k u := by
  unfold referenceWeighted
  positivity

theorem measurable_referenceWeighted (k : ℝ) : Measurable (referenceWeighted k) := by
  unfold referenceWeighted edgeCharacteristic
  fun_prop

theorem edgeCharacteristic_norm_bound (k u : ℝ) :
    ‖edgeCharacteristic k u‖ ≤ Real.exp (-(u^2/2))*(1+|k| *|u|^3/6) := by
  unfold edgeCharacteristic
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine (norm_add_le _ _).trans_eq ?_
  simp [norm_pow, norm_mul, Real.norm_eq_abs]

noncomputable def gaussianResidualTailMass : ℝ :=
  ∫ u : ℝ, (1+(29/6)*u^2)*Real.exp (-(1/4:ℝ)*u^2)

theorem reference_weighted_tail (k : ℝ) (hk : |k| ≤ 29) (L : ℝ) (hL : 1 ≤ L) :
    IntegrableOn (referenceWeighted k) {u : ℝ | L < |u|} ∧
      (∫ u in {u : ℝ | L < |u|}, referenceWeighted k u) ≤
        Real.exp (-L^2/4)*gaussianResidualTailMass := by
  let F : ℝ → ℝ := fun u => (1+(29/6)*u^2)*Real.exp (-(1/4:ℝ)*u^2)
  let G : ℝ → ℝ := fun u => Real.exp (-L^2/4)*F u
  have hG0 (u : ℝ) : 0 ≤ G u := by unfold G F; positivity
  have hbase := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h2 : Integrable (fun u : ℝ => u^2*Real.exp (-(1/4:ℝ)*u^2)) := by
    simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq
      (b := (1/4:ℝ)) (by norm_num) (s := 2) (by norm_num)
  have hF : Integrable F := by
    convert hbase.add (h2.const_mul (29/6)) using 1
    funext u
    unfold F
    simp only [Pi.add_apply]
    ring
  have hG : Integrable G := hF.const_mul _
  have hS : MeasurableSet {u : ℝ | L < |u|} := measurableSet_lt measurable_const measurable_id.abs
  have hpt : ∀ᵐ u ∂((volume : Measure ℝ).restrict {u : ℝ | L < |u|}), referenceWeighted k u ≤ G u := by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hUL : L < |u| := hu
    have hu1 : 1 ≤ |u| := hL.trans hUL.le
    have hu0 : 0 < |u| := zero_lt_one.trans_le hu1
    have huSq : L^2 ≤ u^2 := by
      calc
        _ ≤ |u|^2 := pow_le_pow_left₀ (by linarith) hUL.le _
        _ = _ := sq_abs u
    unfold referenceWeighted
    calc
      _ ≤ Real.exp (-(u^2/2))*(1+|k| *|u|^3/6)/|u| :=
        div_le_div_of_nonneg_right (edgeCharacteristic_norm_bound k u) (abs_nonneg _)
      _ = Real.exp (-(u^2/2))*(1/|u|+|k| *|u|^2/6) := by field_simp [hu0.ne']
      _ ≤ Real.exp (-(u^2/2))*(1+(29/6)*u^2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        have h1 : 1/|u| ≤ 1 := by exact div_le_one_of_le₀ hu1 (abs_nonneg u)
        have h2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ |u|^2 by positivity)
        rw [sq_abs] at h2 ⊢
        linarith
      _ ≤ G u := by
        have heq : G u = Real.exp (-L^2/4-u^2/4)*(1+(29/6)*u^2) := by
          unfold G F
          rw [show -L^2/4-u^2/4 = -L^2/4+ (-(1/4:ℝ)*u^2) by ring, Real.exp_add]
          ring
        rw [heq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
  have hW : IntegrableOn (referenceWeighted k) {u : ℝ | L < |u|} := by
    refine hG.integrableOn.mono' (measurable_referenceWeighted k).aestronglyMeasurable ?_
    filter_upwards [hpt] with u hh
    rwa [Real.norm_of_nonneg (referenceWeighted_nonnegative _ _)]
  refine ⟨hW,?_⟩
  calc
    _ ≤ ∫ u in {u : ℝ | L < |u|}, G u := integral_mono_ae hW hG.integrableOn hpt
    _ ≤ ∫ u, G u := setIntegral_le_integral hG (Eventually.of_forall hG0)
    _ = _ := by unfold G gaussianResidualTailMass F; rw [integral_const_mul]

#print axioms reference_weighted_tail
end StrongMaximalEndpoint
