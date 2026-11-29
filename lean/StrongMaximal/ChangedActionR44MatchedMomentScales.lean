import StrongMaximal.ChangedActionR44SelectedMatchedProfile
import StrongMaximal.MatchedActionRemainder

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

noncomputable def R44_logScale (N : ℕ) : ℝ := Real.log (N:ℝ)/(N:ℝ)
noncomputable def R44_rootScale (N : ℕ) : ℝ := Real.sqrt (R44_logScale N)

theorem R44_logScale_tendsto_zero : Tendsto R44_logScale atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).tendsto_div_nhds_zero

theorem R44_rootScale_tendsto_zero : Tendsto R44_rootScale atTop (𝓝 0) := by
  unfold R44_rootScale
  simpa only [R44_rootScale,Function.comp_def,Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp R44_logScale_tendsto_zero

theorem R44_rootScale_pos {N : ℕ} (hN : 1<N) : 0<R44_rootScale N := by
  have H : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos H) (by linarith only [H]))

theorem R44_rootScale_sq {N : ℕ} (hN : 1<N) : R44_rootScale N^2=R44_logScale N := by
  have H : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  exact Real.sq_sqrt (div_nonneg (Real.log_nonneg H.le) (by positivity))

set_option maxHeartbeats 5500000 in
/-- A genuinely matched action has the precise displacement and
mean loss of the original paper, with no assumed optimizing sequence. -/
theorem R44_matched_action_and_mean_scales (a : ℕ→ℝ) (N : ℕ→ℕ) (μ C : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hN : Tendsto N atTop atTop)
    (hGate : ∀ᶠ n : ℕ in atTop, a n≤μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (N n) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (N n)) :
    Tendsto (fun n => (a n-μ)/R44_rootScale (N n)) atTop (𝓝 (-Real.sqrt μ/2)) ∧
    Tendsto (fun n => (μ-actionMean (a n))/R44_logScale (N n)) atTop (𝓝 ((μ-1)/8)) := by
  have hμp : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  let x (n : ℕ) := R44_exactMatchedDistance μ C (N n)
  let V (n : ℕ) := R44_rootScale (N n)
  let h (n : ℕ) := a n-μ
  let m (n : ℕ) := μ-actionMean (a n)
  have hBig : ∀ᶠ n : ℕ in atTop, 1<N n := hN.eventually (eventually_gt_atTop 1)
  obtain ⟨hXN,hXZ⟩ := R44_matched_distance_scale μ C hμp
  have hxN : Tendsto (fun n => x n/V n) atTop (𝓝 (Real.sqrt μ)) := hXN.comp hN
  have hxZ : Tendsto x atTop (𝓝 0) := hXZ.comp hN
  have hhZ : Tendsto (fun n => |h n|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hxZ
    · exact Eventually.of_forall (fun _ => abs_nonneg _)
    · exact hGate.mono (fun n H => H.2.1)
  have hM : Tendsto (fun n => m n/V n) atTop (𝓝 0) := by
    have B : Tendsto (fun n => (x n/V n)*(x n/2)) atTop (𝓝 0) := by
      have H := hxN.mul (hxZ.div_const 2)
      simpa only [zero_div,mul_zero] using H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
    · filter_upwards [hBig] with n hn
      exact div_nonneg (sub_nonneg.mpr (mean_action_le_mu hμ _)) (R44_rootScale_pos hn).le
    · filter_upwards [hBig,hGate] with n hn hg
      have hV : 0<V n := R44_rootScale_pos hn
      have hx₀ : 0≤x n := (abs_nonneg _).trans hg.2.1
      have hm := R44_action_mean_loss_upper (a n) μ hμ hg.1
      have hu : (μ-a n)^2≤(x n)^2 := by
        have H : μ-a n≤x n := by
          have A := hg.2.1
          rwa [abs_of_nonpos (sub_nonpos.mpr hg.1),neg_sub] at A
        exact pow_le_pow_left₀ (sub_nonneg.mpr hg.1) H 2
      have J : m n/V n≤(x n)^2/2/V n := div_le_div_of_nonneg_right
        (hm.trans (div_le_div_of_nonneg_right hu (by norm_num))) hV.le
      exact J.trans_eq (by ring)
  have hH : Tendsto (fun n => h n/V n) atTop (𝓝 (-Real.sqrt μ/2)) := by
    have H := (hxN.neg.sub hM).div_const 2
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hGate,hBig] with n hg hn
    have he : 2*h n+m n= -x n := by
      have A := hg.2.2
      unfold matchedEll at A
      dsimp only [h,m,x] at *
      linarith only [A]
    change (-(x n/V n)-m n/V n)/2=h n/V n
    field_simp [(R44_rootScale_pos hn).ne']
    rw [show -x n-m n=2*h n by linarith only [he],mul_div_assoc]
  refine ⟨hH,?_⟩
  let p := actionP μ/2
  have hLead : Tendsto (fun n => p*(h n/V n)^2) atTop (𝓝 ((μ-1)/8)) := by
    have H := (tendsto_const_nhds (x:=p)).mul (hH.pow 2)
    have E : p*(-Real.sqrt μ/2)^2=(μ-1)/8 := by
      rw [div_pow,neg_sq,Real.sq_sqrt hμp.le]
      unfold p
      rw [actionP_mu hμ]
      field_simp [hμp.ne']
      <;> ring
    rwa [E] at H
  let R (n : ℕ) := (m n-p*(h n)^2)/(V n)^2
  have hR : Tendsto R atTop (𝓝 0) := by
    have hUpper := ((tendsto_const_nhds (x:=(11/9:ℝ))).mul (hH.pow 2)).mul hhZ
    simp only [mul_zero] at hUpper
    apply tendsto_iff_dist_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    · exact Eventually.of_forall (fun _ => dist_nonneg)
    · filter_upwards [hBig,hhZ.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn hh
      have J := actionMean_quadratic_remainder hμ (a:=a n) hh.le
      have hV : 0<V n := R44_rootScale_pos hn
      change dist (R n) 0 ≤ (11/9:ℝ)*(h n/V n)^2*|h n|
      rw [Real.dist_eq,sub_zero]
      unfold R
      rw [abs_div,abs_of_nonneg (sq_nonneg (V n))]
      refine (div_le_div_of_nonneg_right J (sq_nonneg (V n))).trans_eq ?_
      rw [pow_succ |h n| 2,sq_abs,div_pow]
      ring
  have H := hLead.add hR
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hBig] with n hn
  change p*(h n/V n)^2+(m n-p*(h n)^2)/(V n)^2=m n/R44_logScale (N n)
  rw [← R44_rootScale_sq hn]
  change _=m n/(V n)^2
  rw [div_pow]
  ring

#print axioms R44_matched_action_and_mean_scales
end StrongMaximalEndpoint
