import StrongMaximal.ChangedActionR44VarianceScales

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

noncomputable def R44_shiftedStandardizedDeficit (a u : ℝ) (N : ℕ) : ℝ :=
  ((N:ℝ)*actionMean a-((N:ℝ)*matchedEll a+u))/Real.sqrt ((N:ℝ)*tiltedVariance a 0)

set_option maxHeartbeats 7000000 in
/-- Compare the moving standardized deficit directly to the original
Gaussian root. This avoids a separate moving-variance implicit root and
retains the same variance correction of the manuscript. -/
theorem R44_shifted_standardized_location_limit (a : ℕ→ℝ) (N : ℕ→ℕ) (μ C u : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hN : Tendsto N atTop atTop)
    (ha : Tendsto a atTop (𝓝 μ))
    (hGate : ∀ᶠ n : ℕ in atTop, a n≤μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (N n) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (N n)) :
    Tendsto (fun n => (R44_shiftedStandardizedDeficit (a n) u (N n)-paperZ μ (N n))*
      Real.sqrt (μ*(N n:ℝ))/Real.log (N n:ℝ)) atTop (𝓝 ((μ-1)/8-C)) := by
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hmS := Real.sqrt_pos.2 hm
  let V (n : ℕ) := R44_rootScale (N n)
  let x (n : ℕ) := R44_exactMatchedDistance μ C (N n)
  let w (n : ℕ) := R44_varianceRatio μ (a n)
  let m (n : ℕ) := μ-actionMean (a n)
  let U (n : ℕ) := Real.log (N n:ℝ)
  let L (n : ℕ) := R44_logScale (N n)
  let Z (n : ℕ) := paperZ μ (N n)
  let W (n : ℕ) := Real.sqrt (μ*(N n:ℝ))
  let X (n : ℕ) := R44_shiftedStandardizedDeficit (a n) u (N n)
  let D (n : ℕ) := W n*Z n/(N n:ℝ)
  have hN₁ : ∀ᶠ n : ℕ in atTop, 1<N n := hN.eventually (eventually_gt_atTop 1)
  have hU : Tendsto U atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hV : Tendsto V atTop (𝓝 0) := R44_rootScale_tendsto_zero.comp hN
  have hx : Tendsto (fun n => x n/V n) atTop (𝓝 (Real.sqrt μ)) :=
    (R44_matched_distance_scale μ C hm).1.comp hN
  obtain ⟨haD,hmLoss⟩ := R44_matched_action_and_mean_scales a N μ C hμ hN hGate
  obtain ⟨hW,hDW⟩ := R44_variance_matched_scales a N μ hμ hN ha haD
  have eD (n : ℕ) : D n=x n+C*L n := by
    unfold D x W Z L R44_exactMatchedDistance R44_logScale
    ring
  have H₁ : Tendsto (fun n => D n/V n) atTop (𝓝 (Real.sqrt μ)) := by
    have H := hx.add (hV.const_mul C)
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [hN₁] with n hn
    have eq : (V n)^2=L n := R44_rootScale_sq hn
    rw [eD,← eq]
    change x n/V n+C*V n=(x n+C*(V n)^2)/V n
    field_simp [(R44_rootScale_pos hn).ne']
    <;> ring
  have hu : Tendsto (fun n => u/U n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hU
  have HB := ((H₁.mul hDW).neg.sub (((tendsto_const_nhds (x:=C)).add hmLoss).add hu)).div hW
    (one_ne_zero : (1:ℝ)≠0)
  have e : (-(Real.sqrt μ*(-(μ-1)/(4*Real.sqrt μ)))-(C+(μ-1)/8+0))/1=(μ-1)/8-C := by
    field_simp [hmS.ne']
    <;> ring
  rw [e] at HB
  apply HB.congr'
  filter_upwards [hN₁,hGate] with n hn hg
  have hNreal : (1:ℝ)<(N n:ℝ) := by exact_mod_cast hn
  have hT : 0<(N n:ℝ) := by linarith only [hNreal]
  have hU₀ : 0<U n := Real.log_pos hNreal
  have hW₀ : 0<W n := Real.sqrt_pos.2 (mul_pos hm hT)
  have hw₀ : 0<w n := Real.sqrt_pos.2 (div_pos (tiltedVariance_pos _ 0 (by norm_num)) hm)
  have hV₀ : 0<V n := R44_rootScale_pos hn
  have eS : Real.sqrt ((N n:ℝ)*tiltedVariance (a n) 0)=W n*w n := by
    unfold W w R44_varianceRatio
    rw [← Real.sqrt_mul (mul_nonneg hm.le hT.le)]
    congr 1
    field_simp [hm.ne']
    <;> ring
  have eL : L n=U n/(N n:ℝ) := rfl
  have eV : (V n)^2=U n/(N n:ℝ) := (R44_rootScale_sq hn).trans eL
  have ex : (N n:ℝ)*x n=W n*Z n-C*U n := by
    change (N n:ℝ)*(W n*Z n/(N n:ℝ)-C*(U n/(N n:ℝ)))=_
    field_simp [hT.ne']
    <;> ring
  have eX : X n=(W n*Z n-C*U n-(N n:ℝ)*m n-u)/(W n*w n) := by
    unfold X R44_shiftedStandardizedDeficit
    rw [eS,hg.2.2,← ex]
    change ((N n:ℝ)*actionMean (a n)-((N n:ℝ)*(μ-x n)+u))/(W n*w n)=_
    unfold m
    ring
  change (-((D n/V n)*((w n-1)/V n))-(C+m n/L n+u/U n))/w n=
    (X n-Z n)*W n/U n
  rw [eX,eL]
  have ehe : (D n/V n)*((w n-1)/V n)=W n*Z n*(w n-1)/U n := by
    calc
      _ = (D n*(w n-1))/(V n)^2 := by ring
      _ = _ := by
        rw [eV]
        unfold D
        field_simp [hT.ne',hU₀.ne']
        <;> ring
  rw [ehe]
  field_simp [hT.ne',hU₀.ne',hW₀.ne',hw₀.ne']
  <;> ring

#print axioms R44_shifted_standardized_location_limit
end StrongMaximalEndpoint
