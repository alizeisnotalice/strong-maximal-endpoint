import StrongMaximal.ChangedActionR43OuterGammaShift
import StrongMaximal.ChangedActionR43OuterSaddleGeometry

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory

set_option maxHeartbeats 4500000 in
/-- Uniform finite-N deficit bound at every low physical state. -/
theorem R43_early_outer_low_deficit (a μ : ℝ) (N k : ℕ) (hN : 0<N) (hk : 99≤k)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (r : ℝ) (hr : r≤(49/50:ℝ)*((k+1:ℕ):ℝ)) :
    R43_trueDeficit a N (k+1) r≤100*R41_referenceDensity a (k+1) r := by
  let f := R41_referenceDensity a (k+1)
  let q : ℝ := 1/100
  let W := R43_signedLeftWeight N q
  let F := fun u : ℝ => (1-u/(N:ℝ)-Real.exp (-u))*f (r-u)
  have ht : 2≤k+1 := by omega
  have hq : 0<q := by unfold q; norm_num
  have hfc : Continuous f := R36_density_continuous a ht
  have hf (x : ℝ) : 0≤f x := (R41_referenceDensity_bounds ha (k+1) x).1
  have hD : R43_trueDeficit a N (k+1) r=(∫ u : ℝ in Ioi 0,F u) := by
    change 1-r/(N:ℝ)+((k+1:ℕ):ℝ)*actionMean a/N-(referencePayoff a N (k+1) r).toReal=_
    rw [← R43_finiteDeficitProfile_exact a μ ha hμ hN ht r,
      R43_finiteDeficit_as_signed_convolution hfc (fun z hz => (R41_referenceDensity_bounds ha (k+1) z).2.2 hz)]
  have hu (u : ℝ) (h : u∈Ioi (0:ℝ)) : f (r-u)≤Real.exp (-q*u)*f r := by
    have e : -q*u= -u/100 := by unfold q; ring
    rw [e]
    exact R43_early_low_density_shift a k hk ha r u hr h.le
  have hF : Continuous F := by unfold F; fun_prop
  have hWi : IntegrableOn (fun u => |W u|) (Ioi (0:ℝ)) := by
    simpa only [pow_zero,one_mul,W] using (R43_signedLeft_abs_moment N 0 hq).1
  have hI : IntegrableOn F (Ioi (0:ℝ)) := by
    refine (hWi.mul_const (f r)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu'
    rw [Real.norm_eq_abs]
    unfold F W R43_signedLeftWeight
    rw [abs_mul,abs_mul,abs_of_nonneg (hf _),abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hu u hu') (abs_nonneg _)).trans_eq (by ring)
  have hE : IntegrableOn (fun u : ℝ => Real.exp (-q*u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a:= -q) (neg_neg_of_pos hq) 0
  have h := integral_mono_ae hI (hE.const_mul (f r)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu'
    have hN' : 0≤u/(N:ℝ) := div_nonneg hu'.le (Nat.cast_nonneg _)
    have h₁ : 1-u/(N:ℝ)-Real.exp (-u)≤1 := by linarith only [hN',Real.exp_nonneg (-u)]
    change F u≤f r*Real.exp (-q*u)
    unfold F
    exact ((mul_le_mul_of_nonneg_right h₁ (hf _)).trans_eq (one_mul _)).trans
      ((hu u hu').trans_eq (mul_comm _ _)))
  rw [hD]
  refine h.trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi (a:= -q) (neg_neg_of_pos hq)]
  norm_num [q]
  ring

set_option maxHeartbeats 6200000 in
/-- Both left outer bands, expressed through the gap from the mean.
The second clause uses the true negative saddle, not a Gaussian surrogate. -/
theorem R43_early_outer_deficit_two_bands (a μ r : ℝ) (N n : ℕ) (hN : 0<N) (hn : 99≤n+15)
    (ha : 1≤a) (ha' : a≤3/2) (hμ : μ=1+Real.exp (-μ))
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let C := 28*R41_densityConst 0/halfNormalFloor
    let gap := saddleMean a 0-r/T
    0<gap →
    R43_trueDeficit a N t r≤ max 100 (2*C/gap)*R41_referenceDensity a t r := by
  intro t T C gap hgap
  have ha₀ : 0≤a := zero_le_one.trans ha
  have hT : 0<T := by unfold T t; positivity
  have hf : 0≤R41_referenceDensity a t r := (R41_referenceDensity_bounds ha₀ t r).1
  by_cases hLo : r≤(49/50:ℝ)*T
  · have e : n+15+1=t := by unfold t; omega
    have h := R43_early_outer_low_deficit a μ N (n+15) hN hn ha₀ hμ r (by rwa [e])
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)
  · let y := r/T
    have hy : 49/50≤y := (le_div_iff₀ hT).2 (lt_of_not_ge hLo).le
    have hy' : y< saddleMean a 0 := by unfold gap y at *; linarith only [hgap]
    obtain ⟨q,hq,hq',he,hL,hA⟩ := R43_outer_negative_saddle_exists a y ha ha' hy hy'
    have hr' : r=T*saddleMean a (-q) := by
      rw [← he]; unfold y; field_simp [hT.ne']
    have h := R43_outer_deficit_at_negative_saddle a μ q n N hN ha₀ hμ hq hA hCut hSkew hErr
    change R43_trueDeficit a N t (T*saddleMean a (-q))≤
      (C/q)*R41_referenceDensity a t (T*saddleMean a (-q)) at h
    rw [← hr'] at h
    have hc : 0≤C := by unfold C R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
    have H : C/q≤2*C/gap := by
      refine (div_le_div_of_nonneg_left hc (by positivity : 0<gap/2) hL).trans_eq ?_
      ring
    exact h.trans (mul_le_mul_of_nonneg_right (H.trans (le_max_right _ _)) hf)

#print axioms R43_early_outer_low_deficit
#print axioms R43_early_outer_deficit_two_bands
end StrongMaximalEndpoint
