import StrongMaximal.ChangedActionR44GaussianScales

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

set_option maxHeartbeats 5800000 in
theorem R44_gaussian_local_location_limits (X : ℕ→ℝ) (N : ℕ→ℕ) (μ c : ℝ)
    (hμ : 0<μ) (hN : Tendsto N atTop atTop)
    (hX : Tendsto (fun n => (X n-paperZ μ (N n))*Real.sqrt (μ*(N n:ℝ))/Real.log (N n:ℝ))
      atTop (𝓝 c)) :
    let Z := fun n : ℕ => paperZ μ (N n)
    let L := fun n : ℕ => Real.log (N n:ℝ)
    let W := fun n : ℕ => Real.sqrt (μ*(N n:ℝ))
    Tendsto X atTop atTop ∧
    Tendsto (fun n => (X n)^2-(Z n)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => X n/Real.sqrt (L n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (X n)^3/W n) atTop (𝓝 0) := by
  intro Z L W
  let P := fun n : ℕ => (X n-Z n)*W n/L n
  let D := fun n : ℕ => X n-Z n
  have hP : Tendsto P atTop (𝓝 c) := hX
  have hBig : ∀ᶠ n : ℕ in atTop, 1<N n := hN.eventually (eventually_gt_atTop 1)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hZ : Tendsto Z atTop atTop := (paperZ_tendsto hμ).comp hN
  have hZL : Tendsto (fun n => Z n/Real.sqrt (L n)) atTop (𝓝 1) :=
    (paperZ_div_sqrt_log_tendsto hμ).comp hN
  obtain ⟨a₁,a₂,a₃⟩ := R44_gaussian_logarithmic_scales μ hμ
  have hWL : Tendsto (fun n => L n/W n) atTop (𝓝 0) := a₁.comp hN
  have hZWL : Tendsto (fun n => Z n*L n/W n) atTop (𝓝 0) := a₃.comp hN
  have hD : Tendsto D atTop (𝓝 0) := by
    have H := hP.mul hWL
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hBig] with n hn
    have h : (1:ℝ)<(N n:ℝ) := by exact_mod_cast hn
    have hW : 0<W n := Real.sqrt_pos.2 (mul_pos hμ (by linarith only [h]))
    have hL' : 0<L n := Real.log_pos h
    unfold P
    change (D n*W n/L n)*(L n/W n)=D n
    field_simp [hW.ne',hL'.ne']
  have hDZ : Tendsto (fun n => D n*Z n) atTop (𝓝 0) := by
    have H := hP.mul hZWL
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hBig] with n hn
    have h : (1:ℝ)<(N n:ℝ) := by exact_mod_cast hn
    have hW : 0<W n := Real.sqrt_pos.2 (mul_pos hμ (by linarith only [h]))
    have hL' : 0<L n := Real.log_pos h
    unfold P
    change (D n*W n/L n)*(Z n*L n/W n)=D n*Z n
    field_simp [hW.ne',hL'.ne']
  have hTop : Tendsto X atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hZ.eventually_ge_atTop (b+1),hD.eventually_const_lt (show (-1:ℝ)<0 by norm_num)]
      with n h₁ h₂
    unfold D at h₂
    linarith only [h₁,h₂]
  have hSQ : Tendsto (fun n => (X n)^2-(Z n)^2) atTop (𝓝 0) := by
    have H := ((hD.pow 2).add (hDZ.const_mul 2))
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at H
    exact H.congr' (Eventually.of_forall (fun n => by unfold D; ring))
  have hXl : Tendsto (fun n => X n/Real.sqrt (L n)) atTop (𝓝 1) := by
    have H := hZL.add (hD.div_atTop (Real.tendsto_sqrt_atTop.comp hL))
    rw [add_zero] at H
    exact H.congr' (Eventually.of_forall (fun n => by simp only [Function.comp_apply]; unfold D; ring))
  refine ⟨hTop,hSQ,hXl,?_⟩
  have H := (hXl.pow 3).mul (a₂.comp hN)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hLs : 0<Real.sqrt (L n) := Real.sqrt_pos.2 (zero_lt_one.trans_le hn)
  change (X n/Real.sqrt (L n))^3*((Real.sqrt (L n))^3/W n)=(X n)^3/W n
  rw [div_pow]
  field_simp [(pow_pos hLs 3).ne']
  <;> ring

set_option maxHeartbeats 5400000 in
/-- Pull the Gaussian tail and PDF through the small, moving standardized
shift, with the remainder measured on the true logarithmic scale. -/
theorem R44_gaussian_tail_pdf_shift (X : ℕ→ℝ) (N : ℕ→ℕ) (μ c : ℝ)
    (hμ : 0<μ) (hN : Tendsto N atTop atTop)
    (hX : Tendsto (fun n => (X n-paperZ μ (N n))*Real.sqrt (μ*(N n:ℝ))/Real.log (N n:ℝ))
      atTop (𝓝 c)) :
    let Z := fun n : ℕ => paperZ μ (N n)
    let L := fun n : ℕ => Real.log (N n:ℝ)
    let W := fun n : ℕ => Real.sqrt (μ*(N n:ℝ))
    Tendsto (fun n => paperNormalPdf (X n)/paperNormalPdf (Z n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (paperNormalTail (X n)-paperNormalTail (Z n))/
      (paperNormalPdf (Z n)*L n/W n)) atTop (𝓝 (-c)) := by
  intro Z L W
  obtain ⟨hTop,hSQ,_,_⟩ := R44_gaussian_local_location_limits X N μ c hμ hN hX
  have hPdf (x : ℝ) : 0<paperNormalPdf x := by unfold paperNormalPdf millsDensity; positivity [Real.pi_pos]
  have hu : Tendsto (fun n => Real.exp (-((X n)^2-(Z n)^2)/2)) atTop (𝓝 1) := by
    have H := hSQ.neg.div_const 2
    simp only [neg_zero,zero_div] at H
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp H
  refine ⟨?_,?_⟩
  · apply hu.congr'
    exact Eventually.of_forall (fun n => by
      change Real.exp (-((X n)^2-(Z n)^2)/2)=paperNormalPdf (X n)/paperNormalPdf (Z n)
      rw [paper_pdf_ratio_exp (Z n) (X n),mul_div_cancel_left₀ _ (hPdf (Z n)).ne']
      congr 2
      ring)
  let P := fun n : ℕ => (X n-Z n)*W n/L n
  let R := fun n : ℕ => (paperNormalTail (X n)-paperNormalTail (Z n))/
      (paperNormalPdf (Z n)*L n/W n)+P n
  have hP : Tendsto P atTop (𝓝 c) := hX
  have hh := ((continuous_abs.continuousAt.tendsto.comp hSQ).div_const 2)
  simp only [Function.comp_def,abs_zero,zero_div] at hh
  have hB := (Real.continuous_exp.continuousAt.tendsto.comp hh).sub_const 1
  simp only [Real.exp_zero,sub_self] at hB
  have hA := (continuous_abs.continuousAt.tendsto.comp hP).mul hB
  rw [mul_zero] at hA
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    · exact Eventually.of_forall (fun _ => dist_nonneg)
    · filter_upwards [hTop.eventually_ge_atTop 0,
        ((paperZ_tendsto hμ).comp hN).eventually_ge_atTop 0,hN.eventually (eventually_gt_atTop 1)]
        with n hx hz hn
      have H := paper_tail_shift_error (Z n) (X n) hz hx
      have hNR : (1:ℝ)<(N n:ℝ) := by exact_mod_cast hn
      have hp : 0<paperNormalPdf (Z n) := hPdf _
      have hw : 0<W n := Real.sqrt_pos.2 (mul_pos hμ (by linarith only [hNR]))
      have hl : 0<L n := Real.log_pos hNR
      have hden : 0<paperNormalPdf (Z n)*L n/W n := by positivity
      have H' := div_le_div_of_nonneg_right H hden.le
      have e₀ : R n=(paperNormalTail (X n)-paperNormalTail (Z n)+(X n-Z n)*paperNormalPdf (Z n))/
          (paperNormalPdf (Z n)*L n/W n) := by
        unfold R P
        field_simp [hw.ne',hl.ne',hp.ne']
        <;> ring
      have e₁ : (|X n-Z n| *paperNormalPdf (Z n)*(Real.exp (|(X n)^2-(Z n)^2|/2)-1))/
          (paperNormalPdf (Z n)*L n/W n)=|P n| *(Real.exp (|(X n)^2-(Z n)^2|/2)-1) := by
        unfold P
        rw [abs_div,abs_mul,abs_of_pos hw,abs_of_pos hl]
        field_simp [hw.ne',hl.ne',hp.ne']
        <;> ring
      change dist (R n) 0≤|P n| * (Real.exp (|(X n)^2-(Z n)^2|/2)-1)
      rw [Real.dist_eq,sub_zero,e₀,abs_div,abs_of_pos hden,← e₁]
      exact H'
  have H := hR.sub hP
  rw [zero_sub] at H
  exact H.congr' (Eventually.of_forall (fun n => by unfold R; ring))

#print axioms R44_gaussian_local_location_limits
#print axioms R44_gaussian_tail_pdf_shift
end StrongMaximalEndpoint
