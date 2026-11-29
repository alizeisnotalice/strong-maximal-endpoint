import StrongMaximal.ChangedActionR43ContactQuotient
import StrongMaximal.ChangedActionR36WeightedTaylor

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- A quadratic majorant may be integrated against the absolute moments
of the signed finite-terminal weight. -/
theorem R43_signed_quadratic_integral_bound (N : ℕ) (q D E : ℝ)
    (hq : 0<q) (hD : 0≤D) (hE : 0≤E) (F : ℝ→ℝ) (hm : Continuous F)
    (h : ∀ u>0, |F u|≤D*u+E*u^2) :
    let W := R43_signedLeftWeight N q
    IntegrableOn (fun u => W u*F u) (Ioi (0:ℝ)) ∧
    |∫ u : ℝ in Ioi 0,W u*F u|≤
      D*(1/q^2+2/((N:ℝ)*q^3))+E*(2/q^3+6/((N:ℝ)*q^4)) := by
  intro W
  let A := fun u : ℝ => D*(u^1* |W u|)+E*(u^2* |W u|)
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  obtain ⟨h₁,h₁'⟩ := R43_signedLeft_abs_moment N 1 hq
  obtain ⟨h₂,h₂'⟩ := R43_signedLeft_abs_moment N 2 hq
  have hA : IntegrableOn A (Ioi (0:ℝ)) := (h₁.const_mul D).add (h₂.const_mul E)
  have hP (u : ℝ) (hu : 0<u) : |W u*F u|≤A u := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h u hu) (abs_nonneg _)).trans_eq (by unfold A; ring)
  have hI : IntegrableOn (fun u => W u*F u) (Ioi (0:ℝ)) := by
    refine hA.mono' (hW.mul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hP u hu
  refine ⟨hI,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hI.norm hA (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]; exact hP u hu)).trans ?_)
  have eq : (∫ u in Ioi (0:ℝ), A u) =
      D*(∫ u in Ioi (0:ℝ), u^1* |W u|)+E*(∫ u in Ioi (0:ℝ), u^2* |W u|) := by
    have e := integral_add (h₁.const_mul D) (h₂.const_mul E)
    change (∫ u in Ioi (0:ℝ),A u)=(∫ u in Ioi (0:ℝ),D*(u^1* |W u|))+
      (∫ u in Ioi (0:ℝ),E*(u^2* |W u|)) at e
    rw [integral_const_mul,integral_const_mul] at e
    exact e
  rw [eq]
  have H₁ := mul_le_mul_of_nonneg_left h₁' hD
  have H₂ := mul_le_mul_of_nonneg_left h₂' hE
  norm_num [Nat.factorial] at H₁ H₂
  simpa only [one_div,pow_one,W] using add_le_add H₁ H₂

set_option maxHeartbeats 6500000 in
/-- Quantitative centered slope: the signed first moment is preserved in the
main term, and only the quadratic remainder uses absolute moments. -/
theorem R43_contact_relative_deficit_slope_error (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let τ := Real.sqrt (t:ℝ)
    let r := (t:ℝ)*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let W := R43_signedLeftWeight N q
    let f := R41_referenceDensity a t
    let h := fun x => R43_trueDeficit a N t (r+x)/f (r+x)
    let M₁ := ∫ u : ℝ in Ioi 0,u*W u
    let B₂ := 32*R41_densityConst 2/τ^3
    let B₃ := 32*R41_densityConst 3/τ^4
    |g 0*deriv h 0+iteratedDeriv 2 g 0*M₁|≤
      (|deriv g 0|^2/g 0)*(1/q^2+2/((N:ℝ)*q^3))+
      (B₃+(|deriv g 0|/g 0)*(B₂/2))*(2/q^3+6/((N:ℝ)*q^4)) := by
  intro t τ r g W f h M₁ B₂ B₃
  let k := deriv g 0
  let j := iteratedDeriv 2 g 0
  let d := g 0
  let F := fun u : ℝ => deriv g (-u)-k*(g (-u)/d)+u*j
  have hq₀ := R43_contact_relative_deficit_first a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr
  have hG := R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold t; positivity)
  have hd : 0<d := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/τ).trans_le hG.2.1
  obtain ⟨hC,hB⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hB₂ : 0≤B₂ := by unfold B₂ R41_densityConst; positivity [Real.pi_pos]
  have hB₃ : 0≤B₃ := by unfold B₃ R41_densityConst; positivity [Real.pi_pos]
  have hG₂ (x : ℝ) : |iteratedDeriv 2 g x|≤B₂ := by simpa only [Nat.reduceAdd] using hB 2 (by norm_num) x
  have hG₃ (x : ℝ) : |iteratedDeriv 3 g x|≤B₃ := by simpa only [Nat.reduceAdd] using hB 3 (by norm_num) x
  have hC₂ : ContDiff ℝ 2 g := hC.of_le (by norm_num)
  have hC₀ : Continuous g := hC.continuous
  have hC₁ : Continuous (deriv g) := by rw [← iteratedDeriv_one]; exact hC.continuous_iteratedDeriv 1 (by norm_num)
  have hF : Continuous F := (hC₁.comp continuous_neg).sub
    (continuous_const.mul ((hC₀.comp continuous_neg).div_const _)) |>.add (continuous_id.mul_const _)
  have hT (u : ℝ) (hu : 0<u) : |F u|≤(|k|^2/d)*u+(B₃+(|k|/d)*(B₂/2))*u^2 := by
    have e : F u=(deriv g (-u)-k+j*u)-(k/d)*(g (-u)-d) := by unfold F; field_simp [hd.ne'] <;> ring
    have h₀ := R41_quadratic_center_control hC₂ B₂ hG₂ (-u)
    change |g (-u)-d|≤|k| * |-u|+(B₂/2)*|-u|^2 at h₀
    rw [abs_neg,abs_of_pos hu] at h₀
    have hD (v : ℝ) : HasDerivAt (deriv g) (iteratedDeriv 2 g v) v := by
      have H := (hC.differentiable_iteratedDeriv 1 (by norm_num) v).hasDerivAt
      rw [← iteratedDeriv_succ] at H
      simpa only [iteratedDeriv_one] using H
    have hD₂ (v : ℝ) : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g v) v := by
      have H := (hC.differentiable_iteratedDeriv 2 (by norm_num) v).hasDerivAt
      rw [← iteratedDeriv_succ] at H
      exact H
    have H := R36_weighted_taylor_first (F:=deriv g) (D:=iteratedDeriv 2 g) (r:=0) (a:=0) (B:=B₃) (k:=0)
      le_rfl hB₃ le_rfl (fun v _ => hD v)
      (fun v _ => ⟨_,hD₂ v,by simpa only [zero_mul,Real.exp_zero,mul_one] using hG₃ v⟩) u hu.le
    simp only [zero_sub,sub_zero,zero_mul,Real.exp_zero,mul_one] at H
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hd]
    exact (add_le_add H (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans_eq (by ring)
  obtain ⟨hI,hW⟩ := R43_signed_quadratic_integral_bound N q (|k|^2/d) (B₃+(|k|/d)*(B₂/2))
    hq (by positivity) (by positivity) F hF hT
  let M := fun u : ℝ => W u*(deriv g (-u)-k*(g (-u)/d))
  let J := fun u : ℝ => j*(u*W u)
  have hJ : IntegrableOn J (Ioi (0:ℝ)) := by
    have H : Integrable (fun u : ℝ => u^1*W u) ((volume:Measure ℝ).restrict (Ioi 0)) :=
      (R43_signed_left_moment_exact N 1 hq).1
    change Integrable J ((volume:Measure ℝ).restrict (Ioi (0:ℝ)))
    simpa only [J,pow_one] using H.const_mul j
  have e (u : ℝ) : W u*F u-J u=M u := by unfold F J M; ring
  have hM : IntegrableOn M (Ioi (0:ℝ)) := by
    exact (hI.sub hJ).congr (Eventually.of_forall e)
  have hEq : (∫ u in Ioi (0:ℝ),W u*F u)=
      (∫ u in Ioi (0:ℝ),M u)+j*M₁ := by
    have e' (u : ℝ) : W u*F u=M u+J u := by unfold F J M; ring
    simp_rw [e']
    have H : (∫ u in Ioi (0:ℝ),M u+J u)=(∫ u in Ioi (0:ℝ),M u)+(∫ u in Ioi (0:ℝ),J u) := integral_add hM hJ
    rw [H]
    unfold J M₁
    rw [integral_const_mul]
  have hA : deriv h 0=(∫ u in Ioi (0:ℝ),M u)/d := hq₀.deriv
  rw [hEq] at hW
  rw [hA,show g 0*((∫ u in Ioi (0:ℝ),M u)/d)=(∫ u in Ioi (0:ℝ),M u) by change d*_= _; field_simp [hd.ne']]
  exact hW

#print axioms R43_signed_quadratic_integral_bound
#print axioms R43_contact_relative_deficit_slope_error
end StrongMaximalEndpoint
