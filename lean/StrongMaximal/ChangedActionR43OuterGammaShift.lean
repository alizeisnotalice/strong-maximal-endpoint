import StrongMaximal.ChangedActionR43OuterSaddleMills

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory

set_option maxHeartbeats 2100000 in
/-- A pointwise left-shift bound for a single integer-Gamma term. -/
theorem R43_early_gamma_shift (k : ℕ) (hk : 0<k) (x u : ℝ)
    (hu : 0≤u) (hx : (101/100:ℝ)*x≤(k:ℝ)) :
    positiveGammaDensity k (x-u)≤Real.exp (-u/100)*positiveGammaDensity k x := by
  by_cases H : x-u≤0
  · rw [show positiveGammaDensity k (x-u)=0 by simp [positiveGammaDensity,max_eq_right H,zero_pow hk.ne']]
    exact mul_nonneg (Real.exp_nonneg _) (positiveGammaDensity_nonneg _ _)
  have hx' : 0<x := by linarith only [lt_of_not_ge H,hu]
  have hr : x-u≤x*Real.exp (-u/x) := by
    have E := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u/x)) hx'.le
    refine (le_of_eq ?_).trans E
    field_simp [hx'.ne'] <;> ring
  have eh : (101/100:ℝ)≤(k:ℝ)/x := (le_div_iff₀ hx').2 hx
  have eg : (k:ℝ)*(-u/x)+(-(x-u))≤ -u/100+(-x) := by
    have h := mul_le_mul_of_nonneg_right eh hu
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  unfold positiveGammaDensity
  rw [max_eq_left (lt_of_not_ge H).le,max_eq_left hx'.le,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    (x-u)^k*Real.exp (-(x-u)) ≤
      (x*Real.exp (-u/x))^k*Real.exp (-(x-u)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lt_of_not_ge H).le hr k) (Real.exp_nonneg _)
    _ = x^k*Real.exp ((k:ℝ)*(-u/x)+(-(x-u))) := by
      rw [mul_pow,← Real.exp_nat_mul,Real.exp_add]
      ring
    _ ≤ x^k*Real.exp (-u/100+(-x)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr eg) (pow_nonneg hx'.le _)
    _ = _ := by rw [Real.exp_add]; ring

set_option maxHeartbeats 3300000 in
/-- Integrate the pointwise bound against the actual Bernoulli sum law;
there is no need to enumerate its finite support. -/
theorem R43_early_low_density_shift (a : ℝ) (k : ℕ) (hk : 99≤k)
    (ha : 0≤a) (r u : ℝ) (hr : r≤(49/50:ℝ)*((k+1:ℕ):ℝ)) (hu : 0≤u) :
    R41_referenceDensity a (k+1) (r-u)≤Real.exp (-u/100)*R41_referenceDensity a (k+1) r := by
  have hk₀ : 0<k := by omega
  let ν := tiltedBernoulliSumRateOne a 0 (k+1)
  have e (x : ℝ) : R41_referenceDensity a (k+1) x=gammaConvolvedDensity k ν x := by
    have h : R41_referenceDensity a (k+1)=R41_physicalDensity a 0 k := by cases k with
      | zero => omega
      | succ k => rfl
    rw [h,R41_physicalDensity_zero_eq_gamma]
  rw [e (r-u),e r]
  unfold gammaConvolvedDensity
  rw [← integral_const_mul]
  have hI (x : ℝ) : Integrable (fun z => positiveGammaDensity k (x-z)) ν := by
    refine (integrable_const (1:ℝ)).mono'
      (((continuous_positiveGammaDensity k).comp (by fun_prop : Continuous (fun z : ℝ => x-z))).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (positiveGammaDensity_nonneg _ _)]
      exact positiveGammaDensity_le_one k hk₀ _
  refine integral_mono_ae (hI _) ((hI _).const_mul _) ?_
  filter_upwards [R41_bernoulliSum_nonneg_ae ha (k+1)] with z hz
  have hk₁ : (99:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have H : (101/100:ℝ)*(r-z)≤(k:ℝ) := by
    push_cast at hr
    linarith only [hr,hz,hk₁]
  rw [show r-u-z=r-z-u by ring]
  exact R43_early_gamma_shift k hk₀ (r-z) u hu H

#print axioms R43_early_gamma_shift
#print axioms R43_early_low_density_shift
end StrongMaximalEndpoint
