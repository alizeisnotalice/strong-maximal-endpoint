import StrongMaximal.ChangedActionPoissonCommonTilt
import StrongMaximal.ChangedActionMillsFiniteJet

namespace StrongMaximalEndpoint

theorem R41_tiltedActionP_hasDerivAt (a θ : ℝ) :
    HasDerivAt (tiltedActionP a) (a*tiltedActionP a θ*(1-tiltedActionP a θ)) θ := by
  let X := fun t : ℝ => actionP a*Real.exp (a*t)
  let B := R36_bernoulliNormalizer a
  have hX : HasDerivAt X (a*X θ) θ := by
    have hL : HasDerivAt (fun t : ℝ => a*t) a θ := by simpa using (hasDerivAt_id θ).const_mul a
    have h := hL.exp.const_mul (actionP a)
    convert h using 1
    unfold X
    ring
  have hB : HasDerivAt B (a*X θ) θ := (hX.const_add (1-actionP a))
  have hb : B θ ≠ 0 := (R36_bernoulliNormalizer_pos a θ).ne'
  have h := hX.div hB hb
  convert h using 1
  · funext t
    change tiltedActionP a t = X t/B t
    unfold tiltedActionP X B R36_bernoulliNormalizer
    congr 1
    ring
  · have he : B θ*tiltedActionP a θ = X θ := (R36_tilted_bernoulli_weights a θ).1
    rw [← he]
    field_simp [hb]
    <;> ring

theorem R41_rateInv_hasDerivAt (θ : ℝ) (hθ : θ<1) :
    HasDerivAt (fun t : ℝ => (1-t)⁻¹) ((1-θ)⁻¹^2) θ := by
  have h := ((hasDerivAt_id θ).const_sub 1).inv (sub_ne_zero.mpr (ne_of_gt hθ))
  convert h using 1
  · rfl
  · simp only [id_eq,neg_neg,one_div,inv_pow]

theorem R41_saddleMean_hasDerivAt_variance (a θ : ℝ) (hθ : θ<1) :
    HasDerivAt (saddleMean a) (tiltedVariance a θ) θ := by
  have h := (R41_rateInv_hasDerivAt θ hθ).add ((R41_tiltedActionP_hasDerivAt a θ).const_mul a)
  convert h using 1
  · rfl
  · unfold tiltedVariance
    ring

theorem R41_tiltedVariance_hasDerivAt_third (a θ : ℝ) (hθ : θ<1) :
    HasDerivAt (tiltedVariance a) (tiltedThird a θ) θ := by
  have hp := R41_tiltedActionP_hasDerivAt a θ
  have h := ((R41_rateInv_hasDerivAt θ hθ).pow 2).add
    ((hp.mul (hp.const_sub 1)).const_mul (a^2))
  convert h using 1
  · funext t
    unfold tiltedVariance
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  · unfold tiltedThird
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.mul_apply]
    ring

noncomputable def R41_tiltedFourth (a θ : ℝ) : ℝ :=
  6*(1-θ)⁻¹^4 + a^4*tiltedActionP a θ*(1-tiltedActionP a θ)*
    (1-6*tiltedActionP a θ+6*(tiltedActionP a θ)^2)

theorem R41_tiltedThird_hasDerivAt_fourth (a θ : ℝ) (hθ : θ<1) :
    HasDerivAt (tiltedThird a) (R41_tiltedFourth a θ) θ := by
  have hp := R41_tiltedActionP_hasDerivAt a θ
  have h := (((R41_rateInv_hasDerivAt θ hθ).pow 3).const_mul 2).add
    (((hp.mul (hp.const_sub 1)).mul ((hp.const_mul 2).const_sub 1)).const_mul (a^3))
  convert h using 1
  · funext t
    unfold tiltedThird
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  · unfold R41_tiltedFourth
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.mul_apply]
    ring

#print axioms R41_saddleMean_hasDerivAt_variance
#print axioms R41_tiltedVariance_hasDerivAt_third
#print axioms R41_tiltedThird_hasDerivAt_fourth
end StrongMaximalEndpoint
