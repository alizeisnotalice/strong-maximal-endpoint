import StrongMaximal.ChangedActionR44InnerLimit

namespace StrongMaximalEndpoint
open Filter
open scoped ENNReal Topology

set_option maxHeartbeats 4000000 in
/-- The actual adaptive recursion loses a strict positive multiple of
(log N)^2/N, at the exact paper threshold and without a free Bellman hypothesis. -/
theorem R44_strict_adaptive_terminal_deficit (μ α C : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hα : 1<α) (hC : (9-μ)/24+α*((μ-1)/8)<C) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ n : ℕ in atTop,
      let t : ℕ := n+18
      let s := (t:ℝ)*μ-Real.sqrt (μ*(t:ℝ))*paperZ μ t+C*Real.log (t:ℝ)
      adaptiveU t s ≤ ENNReal.ofReal (1-κ*(Real.log (t:ℝ))^2/(t:ℝ)) := by
  obtain ⟨Λ,c,t₀,a,q,hΛ,_,hc,ha,hq,hProf⟩ := R44_selected_matched_profiles μ α C hμ hα
  let g := C-((9-μ)/24+α*((μ-1)/8))
  have hg : 0<g := sub_pos.mpr hC
  let u := -4*(t₀:ℝ)
  let T : ℕ→ℕ := fun n => n+18
  let L : ℕ→ℝ := fun n => Real.log (T n:ℝ)
  let B := fun n : ℕ => R44_baseGaussianDensity μ (T n)
  let r := fun n : ℕ => (T n:ℝ)*matchedEll (a n)+u
  let I := fun n : ℕ => R43_innerPayoff (a n) (matchedEll (a n)) α
    (Λ*(actionMean (a n)-a n)^2/(T n:ℝ)) c (T n) (T n) (r n)
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have ht : Tendsto T atTop atTop := tendsto_add_atTop_nat 18
  have hJ : Tendsto (fun n => ((I n).toReal-1)/(B n*L n)) atTop (𝓝 (-g)) := by
    have J := R44_actual_inner_log_coefficient a q μ α C Λ u c t₀ hμ hΛ hc ha hq hProf
    have e : (9-μ)/24-C+α*((μ-1)/8)= -g := by unfold g; ring
    rwa [e] at J
  have hD := ((R44_baseGaussianDensity_ratio hm).comp ht).eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  refine ⟨g/4,by positivity,?_⟩
  filter_upwards [hProf,hJ.eventually_lt_const (show -g< -(g/2) by linarith only [hg]),hD]
    with n hP hJ hD
  have hNat : 1<T n := by unfold T; omega
  have hT' : (1:ℝ)<(T n:ℝ) := by exact_mod_cast hNat
  have hTP : 0<(T n:ℝ) := by linarith only [hT']
  have hLP : 0<L n := Real.log_pos hT'
  have hBP : 0<B n := R44_baseGaussianDensity_pos hm (by unfold T; omega)
  have hB : 0<B n*L n := mul_pos hBP hLP
  have hF : (referencePayoff (a n) (T n) (T n) (r n)) ≠ ⊤ :=
    (R36_reference_toReal_finite (a n) (by unfold T; omega) (T n) (r n)).2
  have hI : I n≠⊤ := by
    unfold I R43_innerPayoff R41_expPhasePayoff
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hF (weightExp_ne_top _),ENNReal.ofReal_ne_top⟩
  have hr : (T n:ℝ)*matchedEll (a n)=(T n:ℝ)*μ-Real.sqrt (μ*(T n:ℝ))*paperZ μ (T n)+C*L n := by
    rw [hP.exact_match]
    change (T n:ℝ)*(μ-R44_exactMatchedDistance μ C (T n))=_
    unfold R44_exactMatchedDistance L
    field_simp [hTP.ne']
    <;> ring
  have H : adaptiveU (T n) ((T n:ℝ)*matchedEll (a n))≤I n := by
    have er : r n=(T n:ℝ)*matchedEll (a n)-4*(t₀:ℝ) := by unfold r u; ring
    unfold I
    rw [er]
    exact hP.upper
  have hD' : L n/(T n:ℝ)/2≤B n := by
    have p : 0<L n/(T n:ℝ) := div_pos hLP hTP
    change (1/2:ℝ)<B n/(L n/(T n:ℝ)) at hD
    calc
      _ = (1/2:ℝ)*(L n/(T n:ℝ)) := by ring
      _ ≤ _ := ((lt_div_iff₀ p).1 hD).le
  have hNrm : (I n).toReal-1< -(g/2)*(B n*L n) := (div_lt_iff₀ hB).1 hJ
  have hC' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD' (show 0≤g/2 by positivity)) hLP.le
  have hC'' : (g/4)*(L n)^2/(T n:ℝ)≤(g/2)*(B n*L n) := by
    convert hC' using 1 <;> ring
  have hi : (I n).toReal≤1-(g/4)*(L n)^2/(T n:ℝ) := by
    linarith only [hNrm,hC'']
  have H₁ := ENNReal.ofReal_le_ofReal hi
  rw [ENNReal.ofReal_toReal hI] at H₁
  rw [hr] at H
  exact H.trans H₁

#print axioms R44_strict_adaptive_terminal_deficit
end StrongMaximalEndpoint
