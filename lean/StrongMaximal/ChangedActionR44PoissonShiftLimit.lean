import StrongMaximal.ChangedActionR44Matched
import StrongMaximal.ChangedActionR44RatioLimit
import StrongMaximal.ChangedActionPoissonCommonTilt

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- Exact ratio decomposition at a translated match; the quadratic term is
retained and treated separately, not set identically to zero. -/
theorem R44_poisson_shifted_exact (a ℓ u : ℝ) (n : ℕ) (ha : 0≤a)
    (hr : 0 < ((n+3:ℕ):ℝ)*ℓ+u) :
    let t : ℕ := n+3
    let r := (t:ℝ)*ℓ+u
    R41_poisson a ℓ t r/(R41_referenceDensity a t r*Real.log (t:ℝ)) =
      (actionP a/8)*(u^2/((t:ℝ)*Real.log (t:ℝ))+
        (R36_actualPairFullDensity a n r/R41_referenceDensity a t r)*
          ((R36_harmonic t-1)/Real.log (t:ℝ))) := by
  intro t r
  have ht : (1:ℝ)<(t:ℝ) := by unfold t; exact_mod_cast (show 1<n+3 by omega)
  have ht₀ : 0<(t:ℝ) := by linarith only [ht]
  have hf : 0<R41_referenceDensity a t r := R36_referenceDensity_pos n hr
  have hL := Real.log_pos ht
  have H : r/(t:ℝ)-ℓ=u/(t:ℝ) := by
    unfold r
    field_simp [ht₀.ne']
    <;> ring
  rw [R36_poisson_closed_pointwise ha ℓ n r]
  unfold R36_closedPoisson
  change (actionP a/8)*((t:ℝ)*(R41_referenceDensity a t r*(r/(t:ℝ)-ℓ)^2)+
    R36_actualPairFullDensity a n r*(R36_harmonic t-1))/
      (R41_referenceDensity a t r*Real.log (t:ℝ)) = _
  rw [H]
  field_simp [ht₀.ne',hf.ne',hL.ne']
  <;> ring

set_option maxHeartbeats 4600000 in
theorem R44_poisson_limit_at_fixed_shifts (a q : ℕ→ℝ) (μ u : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ)) (hq : Tendsto q atTop (𝓝 0))
    (hGate : ∀ᶠ n : ℕ in atTop, 0≤a n ∧ a n≤3 ∧ 0 < q n ∧ q n≤1/12 ∧ |(1+q n)*a n|≤3) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let ℓ := saddleMean (a n) (-q n)
      let r := (t:ℝ)*ℓ+u
      R41_poisson (a n) ℓ t r/(R41_referenceDensity (a n) t r*Real.log (t:ℝ)))
      atTop (𝓝 ((μ-1)/8)) := by
  let T (n : ℕ) : ℝ := ((n+18:ℕ):ℝ)
  have ht : Tendsto T atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 18)
  have hlog : Tendsto (fun n => Real.log (T n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hH := R44_harmonic_ratio.comp (tendsto_add_atTop_nat 18)
  have haP : Tendsto (fun n => actionP (a n)/8) atTop (𝓝 (actionP μ/8)) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).add (Real.continuous_exp.continuousAt.tendsto.comp ha)
    have H₀ : 1+Real.exp μ≠0 := by positivity
    simpa only [actionP,Function.comp_def] using (H.inv₀ H₀).div_const 8
  have hqterm : Tendsto (fun n => u^2/(T n*Real.log (T n))) atTop (𝓝 0) := by
    have H : Tendsto (fun n => u^2/T n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    simpa only [div_div] using H.div_atTop hlog
  have H := haP.mul (hqterm.add ((R44_actual_aux_ratio_sequence a q μ u hμ ha hq hGate).mul hH))
  have e : actionP μ/8*(0+μ*1)=(μ-1)/8 := by
    rw [actionP_mu hμ]
    have hp : μ≠0 := by linarith only [hμ,Real.exp_pos (-μ)]
    field_simp [hp]
    <;> ring
  rw [e] at H
  apply H.congr'
  filter_upwards [hGate,ht.eventually_ge_atTop (2*(|u|+1))] with n hh htime
  let ℓ := saddleMean (a n) (-q n)
  have h1 : (1:ℝ)+q n≤2 := by linarith only [hh.2.2.2.1]
  have h0 : 0<(1:ℝ)+q n := by linarith only [hh.2.2.1]
  have hinv : (1:ℝ)/2≤(1+q n)⁻¹ := by
    simpa only [one_div] using inv_anti₀ h0 h1
  have hℓ : (1:ℝ)/2≤ℓ := by
    unfold ℓ saddleMean
    rw [sub_neg_eq_add]
    have H := mul_nonneg hh.1 (tiltedActionP_nonneg (a n) (-q n))
    linarith only [hinv,H]
  have hr : 0<T n*ℓ+u := by
    have hT : 0≤T n := by unfold T; positivity
    have Hp := mul_le_mul_of_nonneg_left hℓ hT
    linarith only [htime,Hp,neg_abs_le u]
  have J := R44_poisson_shifted_exact (a n) ℓ u (n+15) hh.1
    (by simpa only [show n+15+3=n+18 by omega] using hr)
  simpa only [show n+15+3=n+18 by omega,T,ℓ,Function.comp_def] using J.symm

#print axioms R44_poisson_shifted_exact
#print axioms R44_poisson_limit_at_fixed_shifts
end StrongMaximalEndpoint
