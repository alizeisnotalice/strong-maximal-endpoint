import StrongMaximal.ChangedActionR43PredecessorShift

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff

/-- Integrate a pointwise affine error against the genuine signed terminal
weight. Positivity is not assumed for that weight. -/
theorem R43_signed_affine_integral_bound (N : ℕ) (q D E : ℝ)
    (hq : 0< q) (hD : 0≤ D) (hE : 0≤ E) (F : ℝ→ℝ) (hm : Continuous F)
    (h : ∀ u>0, |F u|≤ D+E*u) :
    let W := R43_signedLeftWeight N q
    IntegrableOn (fun u => W u*F u) (Ioi (0:ℝ)) ∧
    |∫ u : ℝ in Ioi 0,W u*F u|≤
      D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)) := by
  intro W
  let A := fun u : ℝ => D* |W u|+E*(u* |W u|)
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  obtain ⟨h₀,h₀'⟩ := R43_signedLeft_abs_moment N 0 hq
  obtain ⟨h₁,h₁'⟩ := R43_signedLeft_abs_moment N 1 hq
  simp only [pow_zero,one_mul,pow_one] at h₀ h₀' h₁ h₁'
  have hA : IntegrableOn A (Ioi (0:ℝ)) := (h₀.const_mul D).add (h₁.const_mul E)
  have hP (u : ℝ) (hu : 0< u) : |W u*F u|≤ A u := by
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
      D*(∫ u in Ioi (0:ℝ), |W u|)+E*(∫ u in Ioi (0:ℝ), u* |W u|) := by
    have e := integral_add (h₀.const_mul D) (h₁.const_mul E)
    change (∫ u in Ioi (0:ℝ),A u)=(∫ u in Ioi (0:ℝ),D* |W u|)+
      (∫ u in Ioi (0:ℝ),E*(u* |W u|)) at e
    rw [integral_const_mul,integral_const_mul] at e
    exact e
  rw [eq]
  have H₀ := mul_le_mul_of_nonneg_left h₀' hD
  have H₁ := mul_le_mul_of_nonneg_left h₁' hE
  norm_num [Nat.factorial] at H₀ H₁
  simpa only [one_div,mul_inv_rev,pow_one,W] using add_le_add H₀ H₁

/-- Compare signed deficit convolutions across one integer time step once
the adjacent centered density identity is supplied. -/
theorem R43_predecessor_signed_deficit_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (N : ℕ) (q B x m₁ m₂ : ℝ) (g G X : ℝ→ℝ)
    (hq : 0<q) (hB : 0≤B) (h₁ : 0≤ m₁) (h₂ : 0≤ m₂)
    (hg : ContDiff ℝ 2 g) (hG : Continuous G)
    (hb : ∀ y, |iteratedDeriv 2 g y|≤B)
    (hgX : ∀ u, Integrable (fun z => g (X z-u)) μ)
    (hX₁ : Integrable (fun z => |X z|) μ) (hX₂ : Integrable (fun z => (X z)^2) μ)
    (hm₁ : (∫ z,|X z| ∂μ)≤ m₁) (hm₂ : (∫ z,(X z)^2 ∂μ)≤ m₂)
    (he : ∀ u, G (-u)=∫ z,g (X z-u) ∂μ)
    (hgI : IntegrableOn (fun u => R43_signedLeftWeight N q u*g (x-u)) (Ioi (0:ℝ)))
    (hGI : IntegrableOn (fun u => R43_signedLeftWeight N q u*G (-u)) (Ioi (0:ℝ))) :
    let W := R43_signedLeftWeight N q
    let D := |deriv g 0| *(|x|+m₁)+(B/2)*(x^2+m₂)
    let E := B*(|x|+m₁)
    |(∫ u : ℝ in Ioi 0,W u*g (x-u))-(∫ u : ℝ in Ioi 0,W u*G (-u))|≤
      D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)) := by
  intro W D E
  let F := fun u => g (x-u)-G (-u)
  have hF : Continuous F := (hg.continuous.comp (by fun_prop)).sub (hG.comp continuous_neg)
  have hc (u : ℝ) (hu : 0<u) : |F u|≤D+E*u := by
    unfold F
    rw [he]
    have e := R43_predecessor_density_expectation_shift μ g X B x u m₁ m₂ hB hg hb
      (hgX u) hX₁ hX₂ hm₁ hm₂
    rw [abs_of_pos hu] at e
    exact e.trans_eq (by unfold D E; ring)
  have H := (R43_signed_affine_integral_bound N q D E hq (by unfold D; positivity)
    (by unfold E; positivity) F hF hc).2
  have e : (∫ u in Ioi (0:ℝ),W u*g (x-u))-(∫ u in Ioi (0:ℝ),W u*G (-u))=
      ∫ u in Ioi (0:ℝ),W u*F u := by
    have h := (integral_sub hgI hGI).symm
    refine h.trans (integral_congr_ae (Eventually.of_forall ?_))
    intro u
    unfold W F
    ring
  rw [e]
  exact H

#print axioms R43_predecessor_signed_deficit_shift
#print axioms R43_signed_affine_integral_bound
end StrongMaximalEndpoint
