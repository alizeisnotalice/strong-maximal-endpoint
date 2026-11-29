import StrongMaximal.ChangedActionR43PhysicalContactScale
import StrongMaximal.ChangedActionR43SignedCurvature

namespace StrongMaximalEndpoint
open Set

theorem R43_negative_saddle_variance_lipschitz (a q : ℝ)
    (ha : |a|≤3) (hq : 0≤q) (hq' : q≤1/12) :
    |tiltedVariance a (-q)-tiltedVariance a 0|≤43*q := by
  have hd (x : ℝ) (hx : x∈Icc (-q) 0) : HasDerivAt (tiltedVariance a) (tiltedThird a x) x :=
    R41_tiltedVariance_hasDerivAt_third a x (hx.2.trans_lt (by norm_num))
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt)
    (fun x (hx : x∈Icc (-q) 0) => by
      rw [(hd x hx).deriv,Real.norm_eq_abs]
      exact tiltedThird_abs_le_43 a x ha (hx.2.trans (by norm_num)))
    (convex_Icc (-q) 0) (show (0:ℝ)∈Icc (-q) 0 from ⟨by linarith only [hq],le_rfl⟩)
    (show -q∈Icc (-q) 0 from ⟨le_rfl,by linarith only [hq]⟩)
  simpa only [Real.norm_eq_abs,sub_zero,abs_neg,abs_of_nonneg hq] using H

theorem R43_negative_saddle_variance_floor (a q : ℝ) (hq : 0≤q) (hq' : q≤1/12) :
    (1/4:ℝ)≤tiltedVariance a (-q) := by
  let v := tiltedVariance a (-q)
  have hθ : -q<1 := by linarith only [hq]
  have hv : 0<v := tiltedVariance_pos a (-q) hθ
  have h := R43_signed_tilt_variance_rescale a (-q) hθ
  rw [sub_neg_eq_add] at h
  change (1+q)^2*v=tiltedVariance ((1+q)*a) 0 at h
  have h₀ := tiltedVariance_one_le ((1+q)*a) 0 le_rfl (by norm_num)
  rw [← h] at h₀
  have hp : (1+q)^2≤(2:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hq']) _
  have hb := mul_le_mul_of_nonneg_right hp hv.le
  linarith only [h₀,hb]

/-- The normalized geometric slope uses the variance at the signed saddle,
not at zero. The translation error is retained relative to the tilt. -/
theorem R43_contact_phase_geometry (a q ℓ δ : ℝ)
    (ha : |a|≤3) (hq : 0<q) (hq' : q≤1/12)
    (hδ : 0≤δ) (hℓ : |actionMean a-ℓ|≤δ*q) :
    let v := tiltedVariance a (-q)
    |(saddleMean a (-q)-ℓ)/(v*q)+1|≤4*(86*q+δ) := by
  intro v
  have hv := R43_negative_saddle_variance_floor a q hq.le hq'
  have hV : 0<v := (by norm_num : (0:ℝ)<1/4).trans_le hv
  have H := R36_signed_saddle_mean_linear_error a (-q) ha
    (by simpa only [abs_neg,abs_of_pos hq] using hq')
  have e : saddleMean a (-q)-ℓ+v*q=
      -(tiltedVariance a 0*(-q)-(saddleMean a (-q)-actionMean a))+
      (v-tiltedVariance a 0)*q+(actionMean a-ℓ) := by ring
  have hV' := R43_negative_saddle_variance_lipschitz a q ha hq.le hq'
  have hG : |(v-tiltedVariance a 0)*q|≤43*q^2 := by
    rw [abs_mul,abs_of_pos hq]
    have h := mul_le_mul_of_nonneg_right hV' hq.le
    nlinarith only [h]
  have hb : |saddleMean a (-q)-ℓ+v*q|≤(86*q+δ)*q := by
    rw [e]
    have h := abs_add_le (-(tiltedVariance a 0*(-q)-(saddleMean a (-q)-actionMean a))) ((v-tiltedVariance a 0)*q)
    rw [abs_neg] at h
    have hJ := add_le_add (h.trans (add_le_add H hG)) hℓ
    exact (abs_add_le _ _).trans (hJ.trans_eq (by ring))
  have e' : (saddleMean a (-q)-ℓ)/(v*q)+1=(saddleMean a (-q)-ℓ+v*q)/(v*q) := by
    rw [add_div,div_self (mul_pos hV hq).ne']
  rw [e',abs_div,abs_of_pos (mul_pos hV hq)]
  calc
    _ ≤ ((86*q+δ)*q)/(v*q) := div_le_div_of_nonneg_right hb (by positivity)
    _ = (86*q+δ)/v := by field_simp [hq.ne',hV.ne']
    _ ≤ 4*(86*q+δ) := by
      apply (div_le_iff₀ hV).2
      have h := mul_le_mul_of_nonneg_left hv (show 0≤86*q+δ by positivity)
      nlinarith only [h]

#print axioms R43_negative_saddle_variance_lipschitz
#print axioms R43_negative_saddle_variance_floor
#print axioms R43_contact_phase_geometry
end StrongMaximalEndpoint
