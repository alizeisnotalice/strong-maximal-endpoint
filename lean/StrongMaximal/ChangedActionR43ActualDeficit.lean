import StrongMaximal.ChangedActionR43AffineDeficitJet

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_reference_toReal_density (a : ℝ) (N : ℕ) {t : ℕ} (ht : 2≤t) (r : ℝ) :
    (referencePayoff a N t r).toReal =
      ∫ z : ℝ, (upperPayoffModel N (r-z)).toReal*R41_referenceDensity a t z := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ,t=k+1 := ⟨t-1,by omega⟩
  have hk : 0<k := by omega
  have hθ : (0:ℝ)<1 := by norm_num
  have hM : actionMGF a 0=1 := by simp [actionMGF,weightExp]
  rw [referencePayoff_centeredTilt a 0 N (k+1) hθ r,hM]
  simp only [one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  rw [centeredWeightedPayoff_toReal_eq_shifted_convolution a 0 N hk hθ]
  have hφ (u : ℝ) : terminalTiltWeight N 0 u=upperPayoffModel N u := by
    simp [terminalTiltWeight,weightExp]
  have hd (z : ℝ) : R41_referenceDensity a (k+1) z =
      actualCenteredTiltedDensity a 0 k (z-((k+1:ℕ):ℝ)*saddleMean a 0) := by
    cases k with
    | zero => omega
    | succ k =>
      change R41_physicalDensity a 0 (k+1) z=_
      simp [R41_physicalDensity,hM,weightExp]
  have e := integral_sub_left_eq_self
      (fun z : ℝ => (upperPayoffModel N (r-z)).toReal*R41_referenceDensity a (k+1) z) volume r
  rw [← e]
  apply integral_congr_ae
  filter_upwards with u
  rw [hφ,hd,sub_sub_cancel]
  congr 2
  ring

theorem R43_density_integral_one (a : ℝ) {t : ℕ} (ht : 2≤t) :
    Integrable (R41_referenceDensity a t) ∧ (∫ z,R41_referenceDensity a t z)=1 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ,t=k+1 := ⟨t-1,by omega⟩
  have hk : 0<k := by omega
  have ht : (0:ℝ)<1 := by norm_num
  have hm : R41_referenceTest a (fun _=>1) (k+1) 0=1 := by
    have h (t : ℕ) : R41_referenceTest a (fun _=>1) t=fun _=>1 := by
      induction t with
      | zero => rfl
      | succ t ih => funext x; simp [R41_referenceTest,ih]
    rw [h]
  rw [R41_physicalDensity_test a 0 ht hk measurable_const] at hm
  simp only [mul_one] at hm
  have hd : R41_referenceDensity a (k+1)=R41_physicalDensity a 0 k := by
    cases k with
    | zero => omega
    | succ k => rfl
  rw [hd]
  have H : Integrable (R41_physicalDensity a 0 k) :=
    ⟨(R41_physicalDensity_continuous a 0 hk).measurable.aestronglyMeasurable,by
      unfold HasFiniteIntegral
      simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (R41_physicalDensity_nonneg a 0 ht k _),hm]
      exact ENNReal.one_lt_top⟩
  have hE := ofReal_integral_eq_lintegral_ofReal H (Eventually.of_forall (R41_physicalDensity_nonneg a 0 ht k))
  rw [hm] at hE
  have K := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_ofReal (integral_nonneg (R41_physicalDensity_nonneg a 0 ht k)),ENNReal.toReal_one] at K
  exact ⟨H,K⟩

theorem R43_density_integrable_moment (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {t : ℕ} (ht : 2≤t) :
    Integrable (fun z => z*R41_referenceDensity a t z) ∧
    (∫ z,z*R41_referenceDensity a t z)=(t:ℝ)*actionMean a := by
  let f := R41_referenceDensity a t
  have H := R43_reference_toReal_density a 1 ht 0
  rw [R36_reference_left_affine a μ ha hμ (by decide : 0<(1:ℕ)) t 0 le_rfl] at H
  have e (z : ℝ) : (upperPayoffModel 1 (0-z)).toReal*f z=(1+z)*f z := by
    by_cases hz : z<0
    · have H : f z=0 := (R41_referenceDensity_bounds ha t z).2.2 hz
      rw [H,mul_zero,mul_zero]
    · have hz0 : 0≤z := le_of_not_gt hz
      have H := R36_reference_left_affine a μ ha hμ (by decide : 0<(1:ℕ)) 0 (0-z) (by linarith)
      change (upperPayoffModel 1 (0-z)).toReal=_ at H
      rw [H]
      norm_num
  change _ = ∫ z,(upperPayoffModel 1 (0-z)).toReal*f z at H
  simp_rw [e] at H
  have hI : Integrable (fun z => (1+z)*f z) := by
    by_contra! h
    rw [integral_undef h] at H
    norm_num at H
    have hA : 0≤actionMean a := by unfold actionMean; positivity [actionP_pos a]
    nlinarith only [H,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hA]
  obtain ⟨hF,h1⟩ := R43_density_integral_one a ht
  have he : (fun z => z*f z) = (fun z => (1+z)*f z)-f := by funext z; simp only [Pi.sub_apply]; ring
  have hi : Integrable (fun z => z*f z) := he ▸ hI.sub hF
  have hAdd : (∫ z,(1+z)*f z) = (∫ z,f z)+(∫ z,z*f z) := by
    have ex : (fun z => (1+z)*f z) = f+(fun z => z*f z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [ex]
    exact integral_add (show Integrable f from hF) hi
  refine ⟨hi,?_⟩
  change (∫ z,f z)=1 at h1
  rw [hAdd,h1] at H
  norm_num at H
  linarith only [H]

theorem R43_finiteDeficitProfile_exact (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    R43_finiteDeficitProfile N (R41_referenceDensity a t) r =
      1-r/(N:ℝ)+(t:ℝ)*actionMean a/N-(referencePayoff a N t r).toReal := by
  let f := R41_referenceDensity a t
  let Φ := fun z : ℝ => (upperPayoffModel N (r-z)).toReal*f z
  have hV := R43_reference_toReal_density a N ht r
  change _=∫ z,Φ z at hV
  have hΦ : Integrable Φ := by
    by_contra! h
    rw [integral_undef h] at hV
    exact (ne_of_gt (R36_reference_toReal_finite a hN t r).1) hV
  obtain ⟨hF,hOne⟩ := R43_density_integral_one a ht
  obtain ⟨hM,hMean⟩ := R43_density_integrable_moment a μ ha hμ ht
  let A := fun z : ℝ => (1-r/(N:ℝ))*f z
  let B := fun z : ℝ => (1/(N:ℝ))*(z*f z)
  let C := fun z : ℝ => Real.exp (-r)*(Real.exp z*f z)
  let D := fun z : ℝ => A z+B z-Φ z
  have hA : Integrable A := hF.const_mul _
  have hB : Integrable B := hM.const_mul _
  have hD : Integrable D := (hA.add hB).sub hΦ
  have hφ₁ (z : ℝ) (hz : z<r) : Φ z=C z := by
    unfold Φ C upperPayoffModel
    rw [ite_eq_left (sub_pos.mpr hz),ENNReal.toReal_ofReal (Real.exp_nonneg _),← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hφ₂ (z : ℝ) (hz : r≤z) : Φ z=A z+B z := by
    unfold Φ A B upperPayoffModel
    have hx : r-z≤0 := sub_nonpos.mpr hz
    rw [ite_eq_right (not_lt_of_ge hx),ENNReal.toReal_ofReal
      (by linarith only [div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg (α:=ℝ) N)])]
    rw [sub_div]
    ring
  have hφ₃ : Φ r=C r := by
    unfold Φ C upperPayoffModel
    rw [sub_self,ite_eq_right (lt_irrefl _)]
    norm_num
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hInd : D=(Iic r).indicator (fun z => A z+B z-C z) := by
    funext z
    by_cases hz : z≤r
    · rw [indicator_of_mem (show z∈Iic r from hz)]
      unfold D
      rcases lt_or_eq_of_le hz with hs | hs
      · rw [hφ₁ z hs]
      · subst z; rw [hφ₃]
    · rw [indicator_of_notMem (show z∉Iic r from hz)]
      unfold D
      rw [hφ₂ z (le_of_not_ge hz),sub_self]
  have hCi : IntegrableOn C (Iic r) :=
    (R43_positive_support_left_integrable (Real.continuous_exp.mul (R36_density_continuous a ht))
      (fun z hz => by change Real.exp z*R41_referenceDensity a t z=0; rw [(R41_referenceDensity_bounds ha t z).2.2 hz,mul_zero]) r).const_mul _
  have hInt (m : Measure ℝ) (hAI : Integrable A m) (hBI : Integrable B m) (hFI : Integrable Φ m) :
      (∫ z,D z ∂m)=(∫ z,A z ∂m)+(∫ z,B z ∂m)-(∫ z,Φ z ∂m) :=
    (integral_sub (hAI.add hBI) hFI).trans (congrArg (fun x : ℝ => x-(∫ z,Φ z ∂m)) (integral_add hAI hBI))
  have e (z : ℝ) : A z+B z-C z=(A+B-C) z := rfl
  have hLR : (∫ z,D z) = ∫ z in Iic r,A z+B z-C z := by rw [hInd,integral_indicator measurableSet_Iic]
  rw [hInt volume hA hB hΦ] at hLR
  have hRight : (∫ z in Iic r,A z+B z-C z)=
      (∫ z in Iic r,A z)+(∫ z in Iic r,B z)-(∫ z in Iic r,C z) :=
    (integral_sub (hA.integrableOn.add hB.integrableOn) hCi).trans
      (congrArg (fun x : ℝ => x-(∫ z in Iic r,C z)) (integral_add hA.integrableOn hB.integrableOn))
  rw [hRight] at hLR
  unfold A B C at hLR
  simp_rw [integral_const_mul] at hLR
  rw [hOne,hMean,← hV] at hLR
  unfold R43_finiteDeficitProfile R43_leftPrimitive R36_exponentialBackward
  change _ = _
  simp only [div_eq_mul_inv] at hLR ⊢
  nlinarith only [hLR]

#print axioms R43_reference_toReal_density
#print axioms R43_density_integrable_moment
#print axioms R43_finiteDeficitProfile_exact
end StrongMaximalEndpoint
