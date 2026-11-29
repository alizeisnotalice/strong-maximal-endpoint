import StrongMaximal.ChangedActionLeftDensity
import Mathlib.NumberTheory.Harmonic.Bounds

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R41_R36_harmonic_bounds (t : ℕ) (ht : 0 < t) :
    0 ≤ R36_harmonic t-1 ∧ R36_harmonic t-1 ≤ Real.log (t:ℝ) := by
  have h0 : (0:ℕ) ∈ Finset.range t := Finset.mem_range.mpr ht
  have hl : 1 ≤ R36_harmonic t := by
    unfold R36_harmonic
    have hs := Finset.single_le_sum (f:=fun i : ℕ => 1/((i:ℝ)+1)) (fun _ _ => by positivity) h0
    simpa using hs
  have h := harmonic_le_one_add_log t
  have he : R36_harmonic t = (harmonic t:ℝ) := by
    unfold R36_harmonic harmonic
    push_cast
    simp only [Nat.cast_succ,one_div]
  rw [← he] at h
  exact ⟨by linarith,by linarith⟩

theorem R41_referenceDensity_zero_centered (a r : ℝ) (n : ℕ) :
    R41_referenceDensity a (n+3) r =
      actualCenteredTiltedDensity a 0 (n+2) (r-((n+3:ℕ):ℝ)*saddleMean a 0) := by
  have hm : actionMGF a 0 = 1 := by simp [actionMGF,weightExp]
  change R41_physicalDensity a 0 (n+2) r = _
  simp only [R41_physicalDensity,hm,one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,
    ENNReal.ofReal_one,mul_one,ENNReal.toReal_one,one_mul,show n+2+1=n+3 by omega]

theorem R41_auxiliary_raw_mixed_sup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a r : ℝ) (n : ℕ), |a| ≤ 3 → 0 < n →
      R36_mixedDensity (n+15) (n+14) a (actionP a) r ≤ C/Real.sqrt (n:ℝ) := by
  obtain ⟨C,hC,hB⟩ := R41_auxSpectralIntegral_abs_bound
  refine ⟨C,hC,?_⟩
  intro a r n ha hn
  let b := ((n+14:ℕ):ℝ)*saddleMean a 0-r
  have H := R41_auxPhysicalDensity_center_value a 0 b (n+13) (n+14) (by omega) ha le_rfl (by norm_num)
  have e : R41_auxPhysicalDensity a 0 (n+15) (n+14) (n+14) b 0 =
      R36_mixedDensity (n+15) (n+14) a (actionP a) r := by
    unfold R41_auxPhysicalDensity b
    simp only [sub_zero,one_mul,zero_sub]
    rw [show tiltedActionP a 0=actionP a by simp [tiltedActionP,actionP],
      show -(((n+14:ℕ):ℝ)*saddleMean a 0-r)+((n+14:ℕ):ℝ)*saddleMean a 0=r by ring]
  simp only [show n+13+1=n+14 by omega,show n+13+2=n+15 by omega,sub_self,e] at H
  have h := hB a b 0 0 n 0 ha (by norm_num) le_rfl (by norm_num) hn (by decide)
  rw [← H,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem R41_auxiliary_pair_sup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a r : ℝ) (n : ℕ), |a| ≤ 3 → 0 < n →
      R36_actualPairFullDensity a (n+13) r ≤ C/Real.sqrt ((n+16:ℕ):ℝ) := by
  obtain ⟨D,hD,hB⟩ := R41_auxiliary_raw_mixed_sup
  refine ⟨50*D,by positivity,?_⟩
  intro a r n ha hn
  let p := actionP a
  let T := ((n+16:ℕ):ℝ)
  let S := Real.sqrt (n:ℝ)
  have hs : 0 < S := by unfold S; positivity
  have hT : 0 < T := by unfold T; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hTs : Real.sqrt T ≤ 5*S := by
    unfold T S
    have H := Real.sqrt_le_sqrt (show ((n+16:ℕ):ℝ) ≤ 25*(n:ℝ) by push_cast; linarith)
    rwa [Real.sqrt_mul (by norm_num : 0≤(25:ℝ)),show Real.sqrt 25=5 by norm_num] at H
  have hp : 0 ≤ p := (actionP_pos a).le
  have hp1 : p ≤ 1 := actionP_le_one a
  have hA : a^2 ≤ 9 := by
    have h := abs_le.mp ha
    nlinarith only [mul_nonneg (show 0 ≤ 3-a by linarith [h.2]) (show 0 ≤ 3+a by linarith [h.1])]
  have hp2 : p*(1-p) ≤ 1 := by nlinarith only [sq_nonneg p,hp1]
  have hp3 : a^2*p*(1-p) ≤ 9 := by
    have H := mul_le_mul hA hp2 (mul_nonneg hp (sub_nonneg.mpr hp1)) (by norm_num)
    nlinarith only [H]
  have hB₁ := hB a r (n+2) ha (by omega)
  have hB₂ := hB a (r-a) n ha hn
  have hB₁' : R36_mixedDensity (n+17) (n+16) a p r ≤ D/S := by
    refine hB₁.trans ?_
    apply div_le_div_of_nonneg_left hD hs
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hB₂0 : 0 ≤ R36_mixedDensity (n+15) (n+14) a p (r-a) :=
    R36_mixedDensity_nonneg _ _ _ _ _ hp (sub_nonneg.mpr hp1)
  unfold R36_actualPairFullDensity
  change R36_mixedDensity (n+17) (n+16) a p r+
    a^2*p*(1-p)*R36_mixedDensity (n+15) (n+14) a p (r-a) ≤ 50*D/Real.sqrt T
  have H := add_le_add hB₁' (mul_le_mul hp3 hB₂ hB₂0 (by norm_num : 0≤(9:ℝ)))
  refine H.trans ?_
  rw [show D/S+9*(D/S)=10*D/S by ring]
  apply (div_le_div_iff₀ hs (Real.sqrt_pos.mpr hT)).mpr
  have H := mul_le_mul_of_nonneg_left hTs (show 0≤10*D by positivity)
  nlinarith only [H]

#print axioms R41_R36_harmonic_bounds
#print axioms R41_auxiliary_pair_sup
end StrongMaximalEndpoint
