import StrongMaximal.ChangedActionR44EndpointGaussianUnits

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

noncomputable def R44_paperThreshold (μ C : ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)*μ-Real.sqrt (μ*(N:ℝ))*paperZ μ N+C*Real.log (N:ℝ)

theorem R44_paperThreshold_exact (μ C : ℝ) {N : ℕ} (hN : 0<N) :
    R44_paperThreshold μ C N=(N:ℝ)*(μ-R44_exactMatchedDistance μ C N) := by
  unfold R44_paperThreshold R44_exactMatchedDistance
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [hN']
  <;> ring

set_option maxHeartbeats 7000000 in
/-- Explicit eventual near and far windows for the true threshold.
The far Chernoff exponent is at most -2 log N; this is already much
smaller than the needed comparison error. -/
theorem R44_budget_threshold_gates (μ C : ℝ) (hμ : 0<μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      let T := (N:ℝ)
      let L := Real.log T
      let W := Real.sqrt T
      let s := R44_paperThreshold μ C N
      let y := s+W*L
      let θ := 32/T
      let η := L/(288*W)
      4 ≤ N ∧ 1 ≤ L ∧ 2*L ≤ s ∧ 0 ≤ y ∧ 0 ≤ η ∧ θ+η ≤ 1/2 ∧ (y-s)/T ≤ 1/2 ∧
      (max (T*μ-s) 0)^2 ≤ K*T*L ∧
      -η*y+T*(μ*(θ+η)+18*(θ+η)^2)  ≤  -2*L := by
  let K := (Real.sqrt μ+1)^2
  let L := fun N : ℕ => Real.log (N:ℝ)
  let W := fun N : ℕ => Real.sqrt (N:ℝ)
  let x := R44_exactMatchedDistance μ C
  let v := R44_rootScale
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hNat
  obtain ⟨hX,hx⟩ := R44_matched_distance_scale μ C hμ
  have HX : Tendsto (fun N => x N/v N) atTop (𝓝 (Real.sqrt μ)) := hX
  have h0 := HX.eventually_const_lt (Real.sqrt_pos.2 hμ)
  have h1 := HX.eventually_lt_const (show Real.sqrt μ<Real.sqrt μ+1 by linarith)
  have hSM := hx.eventually_lt_const (half_pos hμ)
  have hLogSmall := R44_logScale_tendsto_zero.eventually_lt_const (show 0<μ/4 by positivity)
  have hS : Tendsto (fun N => L N/W N) atTop (𝓝 0) := by
    simpa only [one_mul] using (R44_gaussian_logarithmic_scales 1 zero_lt_one).1
  have hηS := hS.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have hD : Tendsto (fun N => (x N/v N)/Real.sqrt (L N)) atTop (𝓝 0) :=
    HX.div_atTop (Real.tendsto_sqrt_atTop.comp hL)
  have hDS := hD.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  refine ⟨K,sq_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),hL.eventually_ge_atTop (max 9216 (max 9216 (2304*(32*μ+1)))),
    h0,h1,hSM,hLogSmall,hηS,hDS] with N hN hL₀ hx0 hx1 hxs hls hsmall hgap
  let T := (N:ℝ)
  let s := R44_paperThreshold μ C N
  let y := s+W N*L N
  let θ := 32/T
  let η := L N/(288*W N)
  have hNR : 4 ≤ T := by unfold T; exact_mod_cast hN
  have ht : 0<T := by linarith only [hNR]
  have hW : 0<W N := Real.sqrt_pos.2 ht
  have hW₁ : 1 ≤ W N := Real.one_le_sqrt.2 (by linarith only [hNR])
  have hW₂ : (W N)^2=T := Real.sq_sqrt ht.le
  have hWS : 0<Real.sqrt (L N) := Real.sqrt_pos.2 (by have H := le_max_left (9216:ℝ) (max 9216 (2304*(32*μ+1))); linarith only [H,hL₀])
  have hL₁ : 1 ≤ L N := by
    have H := (le_max_left (9216:ℝ) (max 9216 (2304*(32*μ+1)))).trans hL₀
    linarith only [H]
  have hL' : 0<L N := zero_lt_one.trans_le hL₁
  have hv : 0<v N := R44_rootScale_pos (by omega)
  have hv₂ : v N^2=L N/T := R44_rootScale_sq (by omega)
  have hx₀ : 0 ≤ x N := ((div_pos_iff_of_pos_right hv).1 hx0).le
  have he : s=T*(μ-x N) := R44_paperThreshold_exact _ _ (by omega)
  have hsp : 2*L N ≤ s := by
    have A : L N/T ≤ μ/4 := hls.le
    have B := (div_le_iff₀ ht).1 A
    have J : T*(μ/2) ≤ s := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith only [hxs]) ht.le
    linarith only [B,J]
  have hxB : x N ≤ (Real.sqrt μ+1)*v N := ((div_lt_iff₀ hv).1 hx1).le
  have hNear : (max (T*μ-s) 0)^2 ≤ K*T*L N := by
    have e : T*μ-s=T*x N := by rw [he]; ring
    rw [e,max_eq_left (mul_nonneg ht.le hx₀),mul_pow]
    have H := pow_le_pow_left₀ hx₀ hxB 2
    rw [mul_pow,hv₂] at H
    refine (mul_le_mul_of_nonneg_left H (sq_nonneg T)).trans_eq ?_
    unfold K
    field_simp [ht.ne']
    <;> ring
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hθη : θ ≤ η := by
    change 32/T  ≤  L N/(288*W N)
    apply (div_le_div_iff₀ ht (by positivity)).2
    have hA : 9216 ≤ L N := (le_max_left _ _).trans hL₀
    have H := mul_le_mul_of_nonneg_right hA hW.le
    have H' := mul_le_mul_of_nonneg_right hW₁ (show 0 ≤ L N*W N by positivity)
    calc
      _ = 9216*W N := by ring
      _ ≤ L N*W N := H
      _ ≤ W N*(L N*W N) := by simpa only [one_mul] using H'
      _ = L N*T := by rw [← hW₂]; ring
  have hη₂ : η ≤ 1/4 := by
    unfold η
    have H : L N/W N <1/2 := hsmall
    have J := (div_lt_iff₀ hW).1 H
    apply (div_le_iff₀ (by positivity)).2
    linarith only [J,hW]
  have hγ : θ+η ≤ 1/2 := by linarith only [hθη,hη₂]
  have hWindow : (y-s)/T ≤ 1/2 := by
    have H : L N/W N<1/2 := hsmall
    have e : (y-s)/T=L N/W N := by
      unfold y
      rw [← hW₂]
      field_simp [hW.ne']
      <;> ring
    rw [e]
    exact H.le
  have ev : v N*Real.sqrt (L N)=L N/W N := by
    unfold v R44_rootScale R44_logScale
    change Real.sqrt (L N/T)*Real.sqrt (L N)=L N/W N
    rw [Real.sqrt_div hL'.le]
    change (Real.sqrt (L N)/W N)*Real.sqrt (L N)=L N/W N
    calc
      _ = (Real.sqrt (L N))^2/W N := by ring
      _ = _ := by rw [Real.sq_sqrt hL'.le]
  have hD' : T*x N ≤ W N*L N/2 := by
    have H : x N/v N/Real.sqrt (L N)<1/2 := hgap
    have J := (div_lt_iff₀ hWS).1 H
    have J' := (div_lt_iff₀ hv).1 J
    rw [show (1/2:ℝ)*Real.sqrt (L N)*v N=(v N*Real.sqrt (L N))/2 by ring,ev] at J'
    have M := mul_le_mul_of_nonneg_left J'.le ht.le
    refine M.trans_eq ?_
    rw [← hW₂]
    field_simp [hW.ne']
    <;> ring
  have hFar : W N*L N/2 ≤ y-T*μ := by
    unfold y
    rw [he]
    linarith only [hD']
  have hE : -η*y+T*(μ*(θ+η)+18*(θ+η)^2) ≤  -2*L N := by
    have hU := mul_le_mul_of_nonneg_left hFar hη
    have hs := pow_le_pow_left₀ (add_nonneg hθ hη) (show θ+η ≤ 2*η by linarith only [hθη]) 2
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 18*T by positivity)
    have eθ : T*μ*θ=32*μ := by unfold θ; field_simp [ht.ne']
    have ee : η*(W N*L N/2)=(L N)^2/576 := by unfold η; field_simp [hW.ne']; ring
    have e₂ : (18*T)*(2*η)^2=(L N)^2/1152 := by
      unfold η
      rw [← hW₂]
      field_simp [hW.ne']
      <;> ring
    have hlarge : 9216 ≤ L N := (le_max_left _ _).trans hL₀
    have hbig : 2304*(32*μ+1) ≤ L N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL₀)
    have K₁ := mul_nonneg (show 0 ≤ L N-9216 by linarith only [hlarge]) hL'.le
    have K₂ := mul_le_mul_of_nonneg_right hbig (show 0 ≤ L N by positivity)
    rw [ee] at hU
    rw [e₂] at hh
    have K₃ := mul_nonneg (show 0 ≤ 32*μ+1 by positivity) (sub_nonneg.mpr hL₁)
    nlinarith only [hU,hh,eθ,K₁,K₂,K₃,hL₁]
  have hY : 0≤y := by
    unfold y
    exact add_nonneg ((show 0≤2*L N by positivity).trans hsp) (mul_nonneg hW.le hL'.le)
  exact ⟨hN,hL₁,hsp,hY,hη,hγ,hWindow,hNear,hE⟩

#print axioms R44_budget_threshold_gates
end StrongMaximalEndpoint
