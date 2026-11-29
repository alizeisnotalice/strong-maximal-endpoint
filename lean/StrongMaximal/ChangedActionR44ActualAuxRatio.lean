import StrongMaximal.ChangedActionR44AuxPairErrors
import StrongMaximal.ChangedActionR44RatioArithmetic

namespace StrongMaximalEndpoint
open Filter

set_option maxHeartbeats 5300000 in
/-- Actual (untilted) physical ratio, uniformly at fixed bounded shifts
from the moving saddle. The tilt factor cancels exactly before estimation. -/
theorem R44_actual_aux_ratio_at_fixed_shifts (M : ℝ) (hM : 0≤M) :
    ∃ B≥0, ∃ n₀ : ℕ, ∀ (a q x : ℝ) (n : ℕ),
      n₀≤n → 0≤a → a≤3 → 0<q → q≤1/12 → |(1+q)*a|≤3 → |x|≤M →
      let t := n+18
      let r := (t:ℝ)*saddleMean a (-q)
      |R36_actualPairFullDensity a (n+15) (r+x)/R41_referenceDensity a t (r+x)-
        tiltedVariance a (-q)|≤B/Real.sqrt ((n+16:ℕ):ℝ) := by
  obtain ⟨C,hC,HC⟩ := R44_aux_pair_error M hM
  let K := 32*R41_densityConst 1
  have hK : 0≤K := by unfold K R41_densityConst; positivity [Real.pi_pos]
  let k := halfNormalFloor/112
  have hk : 0<k := by unfold k; positivity [halfNormalFloor_pos]
  let T := fun n : ℕ => ((n+16:ℕ):ℝ)
  have ht : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 16)
  have htS := Real.tendsto_sqrt_atTop.comp ht
  have hπ : 0<Real.pi*halfNormalFloor := mul_pos Real.pi_pos halfNormalFloor_pos
  have hN : ∀ᶠ n : ℕ in atTop, (16:ℝ)^6≤T n ∧ (43:ℝ)^2≤T n ∧
      R41_zeroConst/(Real.pi*halfNormalFloor)≤T n ∧ K*M/k≤Real.sqrt (T n) := by
    filter_upwards [ht.eventually_ge_atTop ((16:ℝ)^6),ht.eventually_ge_atTop ((43:ℝ)^2),
      ht.eventually_ge_atTop (R41_zeroConst/(Real.pi*halfNormalFloor)),
      htS.eventually_ge_atTop (K*M/k)] with n h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨n₀,HN⟩ := eventually_atTop.mp hN
  refine ⟨10*C/k,by positivity,n₀,?_⟩
  intro a q x n hn ha ha' hq hq' hqa hx t r
  obtain ⟨hCut,hSkew,hErr,hKrg⟩ := HN n hn
  have hErrT : R41_zeroConst≤(Real.pi*halfNormalFloor)*T n := by
    have H := (div_le_iff₀ hπ).1 hErr
    simpa only [mul_comm (T n)] using H
  have hT : 0<T n := by unfold T; positivity
  have hs : 0<Real.sqrt (T n) := Real.sqrt_pos.2 hT
  let θ := -q
  let g := actualCenteredTiltedDensity a θ (n+17)
  let P := tiltedActionP a θ
  let w₁ := (1-θ)⁻¹^2
  let w₂ := a^2*P*(1-P)
  let T' := (t:ℝ)
  have hNat : T n≤T' := by unfold T' T t; exact_mod_cast (show n+16≤n+18 by omega)
  have hT' : 0<T' := hT.trans_le hNat
  have e₁ : n+2+16=n+18 := by omega
  have e₂ : n+2+15=n+17 := by omega
  have hc : halfNormalFloor/28/Real.sqrt T'≤g 0 := by
    have hbig : R41_zeroConst≤(Real.pi*halfNormalFloor)*T' :=
      hErrT.trans (mul_le_mul_of_nonneg_left hNat hπ.le)
    have J := (R43_signed_centered_bounds a q (n+2) hq hq' hqa
      (by rw [e₁]; exact hCut.trans hNat) (by rw [e₁]; exact hSkew.trans hNat)
      (by rw [e₁]; exact hbig)).2.1
    simpa only [e₁,e₂] using J
  have hs₂ : Real.sqrt T'≤2*Real.sqrt (T n) := by
    have H : T'≤4*T n := by unfold T' T t; push_cast; linarith only [show 0≤(n:ℝ) by positivity]
    have J := Real.sqrt_le_sqrt H
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at J
  have hc' : 2*k/Real.sqrt (T n)≤g 0 := by
    refine le_trans ?_ hc
    have H := div_le_div_of_nonneg_left (show 0≤halfNormalFloor/28 by positivity [halfNormalFloor_pos])
      (Real.sqrt_pos.2 hT') hs₂
    unfold k
    convert H using 1
    ring
  have hLip : |g x-g 0|≤k/Real.sqrt (T n) := by
    have J := R44_signed_density_lipschitz a q (n+2) hq.le hq' hqa x 0
    simp only [e₁,e₂,sub_zero] at J
    refine J.trans ?_
    change K/T'*|x|≤k/Real.sqrt (T n)
    rw [mul_comm (K/T') |x|,← mul_div_assoc,mul_comm |x| K]
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hK) hT'.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK hM) hT hNat)).trans ?_
    have HR := (div_le_iff₀ hk).1 hKrg
    apply (div_le_iff₀ hT).2
    calc
      K*M ≤ Real.sqrt (T n)*k := HR
      _ = k/Real.sqrt (T n)*T n := by
        have e := Real.sq_sqrt hT.le
        field_simp [hs.ne']
        nlinarith only [e,congrArg (fun u : ℝ => k*u) e]
  have hg : k/Real.sqrt (T n)≤g x := by
    have H := (abs_le.mp hLip).1
    rw [mul_div_assoc] at hc'
    linarith only [H,hc']
  obtain ⟨hF₁,hF₂⟩ := HC a q x n ha ha' hq hq' hqa hx hCut hSkew hErrT
  have hw₁ : 0≤w₁ := by unfold w₁; positivity
  have hP₀ : 0≤P := tiltedActionP_nonneg a θ
  have hP₁ : P≤1 := tiltedActionP_le_one a θ
  have hw₂ : 0≤w₂ := mul_nonneg (mul_nonneg (sq_nonneg a) hP₀) (sub_nonneg.mpr hP₁)
  have hW : w₁+w₂≤10 := by
    have H : (1-θ)⁻¹ ≤ 1 := by
      have J : 1≤1-θ := by unfold θ; linarith only [hq]
      simpa only [inv_one] using inv_anti₀ (show (0:ℝ)<1 by norm_num) J
    have H₀ : 0≤(1-θ)⁻¹ := by
      apply inv_nonneg.mpr
      unfold θ
      linarith only [hq]
    have hw₁' : w₁≤1 := by unfold w₁; simpa only [one_pow] using pow_le_pow_left₀ H₀ H 2
    have hh : a^2≤9 := (pow_le_pow_left₀ ha ha' 2).trans (by norm_num)
    have hp : P*(1-P)≤1 := (mul_le_mul hP₁ (show 1-P≤1 by linarith only [hP₀])
      (sub_nonneg.mpr hP₁) zero_le_one).trans_eq (by ring)
    have hh' : w₂≤9 := by
      unfold w₂
      rw [mul_assoc]
      exact (mul_le_mul hh hp (mul_nonneg hP₀ (sub_nonneg.mpr hP₁)) (by norm_num)).trans_eq (by ring)
    linarith only [hw₁',hh']
  have F := R44_common_aux_ratio_arithmetic (T n) k C w₁ w₂ _ _ (g x) hT hk hw₁ hw₂ hg hF₁ hF₂
  have e₃ : n+2+13=n+15 := by omega
  have e₄ : n+2+17=n+19 := by omega
  have JJ := congrFun (R43_actual_aux_ratio_fixed_tilt a q (n+2) hq) x
  simp only [e₁,e₂,e₃,e₄,Pi.div_apply] at JJ
  change R36_actualPairFullDensity a (n+15) (r+x)/R41_referenceDensity a t (r+x) =
    (w₁*R41_auxPhysicalDensity a θ (n+19) (n+18) t 0 x+
      w₂*R41_auxPhysicalDensity a θ (n+17) (n+16) t a x)/(g x) at JJ
  rw [JJ,show tiltedVariance a (-q)=w₁+w₂ from rfl]
  refine F.trans ?_
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hC) hk.le) hs.le

#print axioms R44_actual_aux_ratio_at_fixed_shifts
end StrongMaximalEndpoint
