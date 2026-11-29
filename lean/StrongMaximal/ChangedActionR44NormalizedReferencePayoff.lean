import StrongMaximal.ChangedActionR44NormalizedDensity
import StrongMaximal.ChangedActionR44TiltScaleLower
import StrongMaximal.ChangedActionR44TerminalLaplaceBounds

namespace StrongMaximalEndpoint
open Filter Set MeasureTheory
open scoped Topology

set_option maxHeartbeats 8300000 in
/-- The actual finite terminal reference payoff at the exactly selected
profile and a fixed physical offset has the paper's precise log coefficient. -/
theorem R44_actual_reference_payoff_log_coefficient
    (a q : ℕ→ℝ) (μ α C Λ u : ℝ) (s : ℕ→ℝ) (t₀ : ℕ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ))
    (hProf : ∀ᶠ n : ℕ in atTop, R44SelectedMatchedData μ α C Λ s t₀ (n+18) (a n) (q n)) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let r := (t:ℝ)*matchedEll (a n)+u
      ((referencePayoff (a n) t t r).toReal-1)/
        (R44_baseGaussianDensity μ t*Real.log (t:ℝ))) atTop (𝓝 ((9-μ)/24-C)) := by
  let T (n : ℕ) : ℕ := n+18
  let L (n : ℕ) := Real.log (T n:ℝ)
  let B (n : ℕ) := R44_baseGaussianDensity μ (T n)
  let A (n : ℕ) := B n*L n
  let r (n : ℕ) := (T n:ℝ)*matchedEll (a n)+u
  let d (n : ℕ) := r n-(T n:ℝ)*actionMean (a n)
  let f (n : ℕ) := R41_referenceDensity (a n) (T n)
  let v (n : ℕ) := (referencePayoff (a n) (T n) (T n) (r n)).toReal
  let E (n : ℕ) := ∫ x : ℝ in Ioi 0,Real.exp (-x)*f n (r n-x)
  let M (n : ℕ) := ∫ x : ℝ in Ioi 0,x*f n (r n-x)
  let F (n : ℕ) := (centeredTiltedSum (a n) 0 (T n)).real (Iio (d n))
  let c := μ/900
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hc : 0<c := by unfold c; positivity
  have hμ₃ : μ≤3 := by
    have H := Real.exp_le_one_iff.mpr (by linarith only [hm] : -μ≤0)
    linarith only [H,hμ]
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat 18
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)
  have hI : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hGate : ∀ᶠ n : ℕ in atTop, |a n|≤3 ∧ a n≤μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (n+18) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (n+18) := by
    filter_upwards [hProf] with n hn
    have A : 0≤a n := zero_le_one.trans hn.one_le_action
    exact ⟨by rw [abs_of_nonneg A]; exact hn.action_le_mu.trans hμ₃,
      hn.action_le_mu,hn.close_action,hn.exact_match⟩
  have hLo := R44_selected_tilt_scale_lower q μ C hm (by
    filter_upwards [hProf] with n hn
    have b := hn.drift_lower
    have h := hn.tilt_lower
    linarith only [b,h])
  have hDen := R44_actual_density_gaussian_scale a μ C u hμ ha hGate
  have hCDF := R44_actual_matched_CDF_log_coefficient a μ C u hμ ha hGate
  have hTP (n : ℕ) : 0<(T n:ℝ) := by unfold T; positivity
  have hLP (n : ℕ) : 0<L n := Real.log_pos (by exact_mod_cast (show 1<T n by unfold T; omega))
  have hBP (n : ℕ) : 0<B n := R44_baseGaussianDensity_pos hm (by unfold T; omega)
  have hAP (n : ℕ) : 0<A n := mul_pos (hBP n) (hLP n)
  obtain ⟨K,hK,n₀,HK⟩ := R44_actual_left_tail_envelope |u| (abs_nonneg u)
  have hTail : Tendsto (fun n => E n/A n+M n/((T n:ℝ)*A n)) atTop (𝓝 0) := by
    have H := hDen.mul (hI.add ((hI.pow 2).const_mul c⁻¹))
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at H
    have H' := H.const_mul K
    rw [mul_zero] at H'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
    · filter_upwards [hProf] with n hP
      have hf (x : ℝ) : 0≤f n x :=
        (R41_referenceDensity_bounds (zero_le_one.trans hP.one_le_action) _ _).1
      have h1 : 0≤E n := setIntegral_nonneg measurableSet_Ioi (fun x _ => mul_nonneg (Real.exp_nonneg _) (hf _))
      have h2 : 0≤M n := setIntegral_nonneg measurableSet_Ioi (fun x hx => mul_nonneg (show 0<x from hx).le (hf _))
      exact add_nonneg (div_nonneg h1 (hAP n).le) (div_nonneg h2 (mul_nonneg (hTP n).le (hAP n).le))
    · filter_upwards [hProf,hLo,eventually_ge_atTop n₀] with n hP hLow hn
      let p := q n
      have hp : 0<p := hP.positive_tilt_size
      have hf (x : ℝ) : 0≤f n x :=
        (R41_referenceDensity_bounds (zero_le_one.trans hP.one_le_action) _ _).1
      have et : n+2+16=T n := by unfold T; omega
      have J := HK (a n) p u (n+2) (by omega) hp hP.small_tilt_size hP.product_gate le_rfl
      simp only [et] at J
      have hnEnv (x : ℝ) (_ : 0 < x) : f n (r n-x)≤K*f n (r n)*Real.exp (-p*x) := by
        have G := J x
        rw [← hP.saddle] at G
        exact G
      obtain ⟨hE,hM⟩ := R44_terminal_tail_integral_bounds (f n) (r n) p K
        (R41_referenceDensity_measurable _ _) hf hp hK hnEnv
      have hKf : 0≤K*f n (r n) := mul_nonneg hK (hf _)
      have hE' : E n ≤ K*f n (r n) := by
        exact hE.trans ((div_le_iff₀ (by positivity : 0<1+p)).2 (by
          nlinarith only [mul_nonneg hKf hp.le]))
      have hqP : 0<p^2 := pow_pos hp _
      have hQ : c*L n≤(T n:ℝ)*p^2 := by
        change c*(L n/(T n:ℝ))≤p^2 at hLow
        rw [← mul_div_assoc] at hLow
        simpa only [mul_comm (T n:ℝ)] using (div_le_iff₀ (hTP n)).1 hLow
      have he1 : E n/A n≤(K*f n (r n)/B n)*(L n)⁻¹ := by
        refine (div_le_div_of_nonneg_right hE' (hAP n).le).trans_eq ?_
        unfold A
        ring
      have he2 : M n/((T n:ℝ)*A n)≤(K*f n (r n)/B n)*(c⁻¹*((L n)⁻¹)^2) := by
        refine (div_le_div_of_nonneg_right hM (mul_nonneg (hTP n).le (hAP n).le)).trans ?_
        calc
          _ = (K*f n (r n))/(((T n:ℝ)*p^2)*A n) := by rw [div_div]; congr 1; ring
          _ ≤ (K*f n (r n))/((c*L n)*A n) :=
            div_le_div_of_nonneg_left hKf (mul_pos (mul_pos hc (hLP n)) (hAP n))
              (mul_le_mul_of_nonneg_right hQ (hAP n).le)
          _ = _ := by unfold A; field_simp [hc.ne',(hBP n).ne',(hLP n).ne'] <;> ring
      change E n/A n+M n/((T n:ℝ)*A n) ≤
        K*(f n (r n)/B n*((L n)⁻¹+c⁻¹*((L n)⁻¹)^2))
      exact (add_le_add he1 he2).trans_eq (by ring)
  have Hv (n : ℕ) : v n=1-d n/(T n:ℝ)-F n+E n+M n/(T n:ℝ) := by
    have e : n+17+1=T n := by unfold T; omega
    have H := R44_actual_terminal_payoff_physical (a n) (r n) (T n) (n+17) (by unfold T; omega) (by omega)
    simp only [e] at H
    have J := R44_actual_left_integral_in_physical_coordinates (a n) (r n) (n+17) (by omega) (fun _ => 1)
    simp only [e,one_mul] at J
    change (∫ z : ℝ in Iio (d n),(1:ℝ) ∂centeredTiltedSum (a n) 0 (T n))=
      (∫ x : ℝ in Ioi 0,f n (r n-x)) at J
    rw [integral_const,smul_eq_mul,mul_one] at J
    have eF : ((centeredTiltedSum (a n) 0 (T n)).restrict (Iio (d n))).real univ=F n := by
      simp [F,Measure.real]
    rw [eF] at J
    change v n=1-d n/(T n:ℝ)-(∫ x : ℝ in Ioi 0,f n (r n-x))+E n+M n/(T n:ℝ) at H
    rwa [← J] at H
  have H := hCDF.neg.add hTail
  rw [add_zero,show -(C-(9-μ)/24)=(9-μ)/24-C by ring] at H
  apply H.congr'
  exact Eventually.of_forall (fun n => by
    change -((F n+d n/(T n:ℝ))/A n)+(E n/A n+M n/((T n:ℝ)*A n))=(v n-1)/A n
    rw [Hv]
    ring)

#print axioms R44_actual_reference_payoff_log_coefficient
end StrongMaximalEndpoint
