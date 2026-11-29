import StrongMaximal.TiltedMomentIdentities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

theorem terminalTilt_positive_real (N : ℕ) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    (terminalTiltWeight N θ z).toReal = Real.exp (-(1-θ)*z) := by
  unfold terminalTiltWeight weightExp upperPayoffModel
  rw [ite_eq_left hz, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), ← Real.exp_add]
  congr 1
  ring

theorem terminalTilt_negative_real (N : ℕ) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    (terminalTiltWeight N θ (-z)).toReal = (1+z/N)*Real.exp (-θ*z) := by
  have hn : 0 ≤ 1+z/(N:ℝ) := by positivity
  unfold terminalTiltWeight weightExp upperPayoffModel
  rw [ite_eq_right (show ¬0 < -z by linarith), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show 1-(-z)/(N:ℝ)=1+z/N by ring, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) hn)]
  rw [show θ*(-z)= -θ*z by ring]
  ring

private theorem powExp_integrable (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun z : ℝ => z^k*Real.exp (-r*z)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=(k:ℝ)) (p:=1) (b:=r) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hr
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

private theorem powExp_integral (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-r*z)) = (k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=r) (by positivity) hr
  rw [show (k:ℝ)+1-1 = (k:ℝ) by ring] at h
  simp only [Real.rpow_natCast] at h
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast,
    Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  simp_rw [neg_mul] 
  rw [h,div_pow,one_pow,one_div,div_eq_mul_inv]
  exact mul_comm _ _

theorem terminalTilt_ray_moments (N k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∫ z : ℝ in Ioi 0, z^k*(terminalTiltWeight N θ z).toReal)
    +(∫ z : ℝ in Ioi 0, z^k*(terminalTiltWeight N θ (-z)).toReal) =
    (k.factorial:ℝ)/(1-θ)^(k+1)+(k.factorial:ℝ)/θ^(k+1)
      +((k+1).factorial:ℝ)/(N*θ^(k+2)) := by
  have hp : (∫ z : ℝ in Ioi 0, z^k*(terminalTiltWeight N θ z).toReal) =
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-(1-θ)*z)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [terminalTilt_positive_real N θ hz]
  have hn : (∫ z : ℝ in Ioi 0, z^k*(terminalTiltWeight N θ (-z)).toReal) =
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-θ*z)+(N:ℝ)⁻¹*(z^(k+1)*Real.exp (-θ*z))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [terminalTilt_negative_real N θ hz, pow_succ, div_eq_mul_inv]
    ring
  rw [hp, hn, integral_add (powExp_integrable θ hθ0 k)
    ((powExp_integrable θ hθ0 (k+1)).const_mul _), integral_const_mul,
    powExp_integral (1-θ) (sub_pos.mpr hθ1), powExp_integral θ hθ0,
    powExp_integral θ hθ0]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms terminalTilt_ray_moments

noncomputable def terminalTiltMoment (N k : ℕ) (θ : ℝ) : ℝ :=
  ∫ z : ℝ, |z|^k*(terminalTiltWeight N θ z).toReal

theorem terminalTiltMoment_integrable (N k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Integrable (fun z : ℝ => |z|^k*(terminalTiltWeight N θ z).toReal) := by
  let f : ℝ → ℝ := fun z => |z|^k*(terminalTiltWeight N θ z).toReal
  have hp : IntegrableOn f (Ioi 0) := by
    refine (powExp_integrable (1-θ) (sub_pos.mpr hθ1) k).congr_fun ?_ measurableSet_Ioi
    intro z hz
    simp only [f,abs_of_pos (mem_Ioi.mp hz),terminalTilt_positive_real N θ hz]
  have hn : IntegrableOn (f ∘ Neg.neg) (Ioi 0) := by
    refine ((powExp_integrable θ hθ0 k).add ((powExp_integrable θ hθ0 (k+1)).const_mul ((N:ℝ)⁻¹))).congr_fun ?_ measurableSet_Ioi
    intro z hz
    simp only [f,Pi.add_apply,Function.comp_apply,abs_neg,abs_of_pos (mem_Ioi.mp hz),terminalTilt_negative_real N θ hz]
    simp only [pow_succ,div_eq_mul_inv]
    ring
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : Neg.neg ⁻¹' (Iic (0:ℝ)) = Ici (0:ℝ) := by
    ext z
    simp
  have hn' : IntegrableOn f (Iic 0) := by
    rw [← hm.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding,he,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact hn
  change Integrable f
  rw [← integrableOn_univ, ← @Iic_union_Ioi _ _ (0:ℝ),integrableOn_union]
  exact ⟨hn',hp⟩

theorem terminalTiltWeight_toReal_integrable (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Integrable (fun z : ℝ => (terminalTiltWeight N θ z).toReal) := by
  simpa only [pow_zero,one_mul] using terminalTiltMoment_integrable N 0 hθ0 hθ1

theorem terminalTiltMoment_exact (N k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    terminalTiltMoment N k θ =
    (k.factorial:ℝ)/(1-θ)^(k+1)+(k.factorial:ℝ)/θ^(k+1)
      +((k+1).factorial:ℝ)/(N*θ^(k+2)) := by
  let f : ℝ → ℝ := fun z => |z|^k*(terminalTiltWeight N θ z).toReal
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : Neg.neg ⁻¹' (Iic (0:ℝ)) = Ici (0:ℝ) := by
    ext z
    simp
  have hI : Integrable f := terminalTiltMoment_integrable N k hθ0 hθ1
  have hr := hm.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Iic (0:ℝ))
  rw [he,integral_Ici_eq_integral_Ioi] at hr
  unfold terminalTiltMoment
  change (∫ z, f z) = _
  rw [← integral_add_compl measurableSet_Ioi hI, compl_Ioi, ← hr]
  convert terminalTilt_ray_moments N k hθ0 hθ1 using 1
  · congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioi <;> intro z hz
    · simp only [f, abs_of_pos (mem_Ioi.mp hz)]
    · simp only [f, abs_neg, abs_of_pos (mem_Ioi.mp hz)]

#print axioms terminalTiltMoment_exact

theorem terminalTiltMass_exact (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    terminalTiltMoment N 0 θ = 1/(θ*(1-θ))+1/(N*θ^2) := by
  rw [terminalTiltMoment_exact N 0 hθ0 hθ1]
  norm_num
  field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne']
  <;> ring

theorem terminalTiltMoment_normalized_le {N : ℕ} (hN : 0 < N) (k : ℕ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1/2) :
    terminalTiltMoment N k θ / terminalTiltMoment N 0 θ ≤
      ((k+1).factorial:ℝ)*θ⁻¹^k := by
  have hr : 0 < 1-θ := by linarith
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let C : ℝ := ((k+1).factorial:ℝ)*θ⁻¹^k
  have hk : (k.factorial:ℝ) ≤ ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hRC : (1-θ)⁻¹^k ≤ θ⁻¹^k :=
    pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hr hθ0).2 (by linarith)) _
  have kpos : 0 ≤ (k.factorial:ℝ) := by positivity
  have ha : (k.factorial:ℝ)/(1-θ)^(k+1) ≤ C*(1/(1-θ)) := by
    rw [pow_succ, div_eq_mul_inv, mul_inv_rev, ← inv_pow, one_div]
    have H := mul_le_mul_of_nonneg_right (mul_le_mul hk hRC (by positivity) (by positivity))
      (show 0 ≤ (1-θ)⁻¹ by positivity)
    unfold C
    convert H using 1 <;> ring
  have hb : (k.factorial:ℝ)/θ^(k+1) ≤ C*(1/θ) := by
    rw [pow_succ, div_eq_mul_inv, mul_inv_rev, ← inv_pow, one_div]
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (show 0 ≤ θ⁻¹^k by positivity)) (show 0 ≤ θ⁻¹ by positivity)
    unfold C
    convert H using 1 <;> ring
  have hc : ((k+1).factorial:ℝ)/(N*θ^(k+2)) = C*(1/(N*θ^2)) := by
    unfold C
    simp only [pow_add,mul_inv_rev,div_eq_mul_inv,← inv_pow,one_mul]
    ring
  have hθ' : θ < 1 := by linarith
  rw [terminalTiltMoment_exact N k hθ0 hθ', terminalTiltMoment_exact N 0 hθ0 hθ']
  norm_num only [zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,pow_one]
  change _ / (1/(1-θ)+1/θ+1/(N*θ^2)) ≤ C
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add ha hb) hc.le
#print axioms terminalTiltMass_exact
#print axioms terminalTiltMoment_normalized_le
end StrongMaximalEndpoint
