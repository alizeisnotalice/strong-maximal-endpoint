import StrongMaximal.ChangedActionR40SaddleTransfer

namespace StrongMaximalEndpoint
open Set

set_option maxHeartbeats 2400000 in
/-- The true fixed-slope right interface used by the clipped assembly.
The displayed time thresholds are independent of a, N and r. -/
theorem R43_fixed_slope_interface_with_cap (α cap : ℝ) (hα : 1<α) (hcap : 0<cap) :
    ∃ ρ A B : ℝ, 0<ρ ∧ ρ ≤ cap ∧ 3*ρ≤1/12 ∧ 0<A ∧ 0<B ∧
    ∀ (a μ κ r : ℝ) (s : ℕ→ℝ) (N p : ℕ),
      μ=1+Real.exp (-μ) → 0≤a → a≤μ → |a-μ|≤ρ/10 → 0 ≤ s (p+3) →
      0<N → 9≤p → p+3≤N →
      A≤((p+3:ℕ):ℝ) → B*(1+Real.log ((p+3:ℕ):ℝ))≤((p+3:ℕ):ℝ) →
      ((p+3:ℕ):ℝ)*saddleMean μ ρ≤r → r≤((p+3:ℕ):ℝ)*saddleMean μ (2*ρ) →
      outerRightBarrier N (p+3) r≤R43_innerPayoff a (matchedEll a) α κ s N (p+3) r := by
  obtain ⟨E,C,L,hE,hC,hL,hClip⟩ := R40_right_clip_actual α 2 1 hα (by norm_num) (by norm_num)
  let M := (α-1)*R41_nearCubicFloor
  have hδ : 0<R41_nearCubicFloor := by unfold R41_nearCubicFloor; positivity
  have hM : 0<M := by unfold M; positivity
  let ρ := min (min cap (1/500:ℝ)) (min (1/(3*(E+1))) (M/(12*(C+1))))
  have hρ : 0<ρ := by unfold ρ; exact lt_min (lt_min hcap (by norm_num)) (lt_min (by positivity) (by positivity))
  have hρ₁ : ρ≤1/500 := (min_le_left _ _).trans (min_le_right _ _)
  have hρcap : ρ ≤ cap := (min_le_left _ _).trans (min_le_left _ _)
  have hρE : ρ≤1/(3*(E+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρC : ρ≤M/(12*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  let x := ρ/2
  have hx : 0<x := by unfold x; positivity
  have hMv : 0≤R41_millsValueConst := by unfold R41_millsValueConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos]
  have hz : 0≤R41_zeroConst := by unfold R41_zeroConst; positivity [R41_geomConst_nonneg 1]
  have hP : 0<Real.pi*halfNormalFloor := mul_pos Real.pi_pos halfNormalFloor_pos
  let A := (16:ℝ)^6+(43:ℝ)^2+R41_zeroConst/(Real.pi*halfNormalFloor)+
    1/x+4/x^2+2*R41_millsValueConst/x^2
  let B := 4*(L+|Real.log R40_prefactor|+1)/(M*x^3)
  have A1 : 0≤(16:ℝ)^6 := by norm_num
  have A2 : 0≤(43:ℝ)^2 := by norm_num
  have A3 : 0≤R41_zeroConst/(Real.pi*halfNormalFloor) := by positivity
  have A4 : 0≤1/x := by positivity
  have A5 : 0≤4/x^2 := by positivity
  have A6 : 0≤2*R41_millsValueConst/x^2 := by positivity
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  refine ⟨ρ,A,B,hρ,hρcap,by linarith,hA,hB,?_⟩
  intro a μ κ r s N p hμ ha haμ haClose hs hN hp hTN hAt hBt hlo hhi
  let T := ((p+3:ℕ):ℝ)
  have hT : 0<T := by unfold T; positivity
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hTN' : T≤(N:ℝ) := by unfold T; exact_mod_cast hTN
  have hμpos : 0<μ := by linarith [Real.exp_pos (-μ)]
  have hμ2 : μ≤2 := by
    have E := Real.exp_le_exp.mpr (neg_nonpos.mpr hμpos.le)
    rw [Real.exp_zero] at E
    linarith
  have hde := R40_fixed_slope_saddle_transfer a μ ρ (r/T) hμ ha haμ hρ (by linarith) haClose
    ((le_div_iff₀ hT).mpr (by nlinarith only [hlo]))
    ((div_le_iff₀ hT).mpr (by nlinarith only [hhi]))
  obtain ⟨θ,hθ,hy⟩ := hde
  have hθ0 : 0<θ := hx.trans_le hθ.1
  have hθ166 : θ≤1/166 := hθ.2.trans (by linarith only [hρ₁])
  have hθE : E*θ≤1 := by
    have HH := mul_le_mul_of_nonneg_left hθ.2 hE
    have TT := (le_div_iff₀ (show 0<3*(E+1) by positivity)).mp hρE
    nlinarith only [HH,TT,hρ]
  have hθC : 4*C*θ≤M := by
    have HH := mul_le_mul_of_nonneg_left hθ.2 (show 0≤4*C by positivity)
    have TT := (le_div_iff₀ (show 0<12*(C+1) by positivity)).mp hρC
    nlinarith only [HH,TT,hρ]
  have haθ : |a-μ|≤θ := haClose.trans (by unfold x at hx; linarith only [hρ,hθ.1])
  have hm0 : 0≤actionMean a-a := by
    have G := Real.exp_le_exp.mpr (neg_le_neg haμ)
    have H : a≤1+Real.exp (-a) := by linarith
    have eq : actionMean a-a=actionP a*Real.exp a*(1+Real.exp (-a)-a) := by
      unfold actionMean actionP
      rw [Real.exp_neg]
      field_simp [show Real.exp a≠0 from (Real.exp_pos _).ne']
      <;> ring
    rw [eq]
    exact mul_nonneg (by positivity [actionP_pos a]) (sub_nonneg.mpr H)
  have hmA : actionMean a≤μ := mean_action_le_mu hμ a
  have hMatch : |saddleMean a 0-matchedEll a|≤2*θ := by
    have tz : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
    have hd : μ-a≤θ := by rwa [abs_of_nonpos (sub_nonpos.mpr haμ),neg_sub] at haθ
    rw [tz,matchedEll,show actionMean a-(2*a-actionMean a)=2*(actionMean a-a) by ring,
      abs_of_nonneg (by positivity)]
    linarith only [hmA,hd]
  have hDiv : 1/(N:ℝ)≤θ := by
    have h : 1/x≤T := (show 1/x≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt
    have hh := (div_le_iff₀ hx).mp (h.trans hTN')
    exact ((div_le_iff₀ hN').mpr (show (1:ℝ)≤x*(N:ℝ) by nlinarith only [hh])).trans hθ.1
  have hPow (k : ℕ) : x^k≤θ^k := pow_le_pow_left₀ hx.le hθ.1 k
  have h4 : 4≤T*θ^2 :=
    ((div_le_iff₀ (pow_pos hx 2)).mp ((show 4/x^2≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt)).trans
      (mul_le_mul_of_nonneg_left (hPow 2) hT.le)
  have hSm : 2*R41_millsValueConst≤T*θ^2 :=
    ((div_le_iff₀ (pow_pos hx 2)).mp ((show 2*R41_millsValueConst/x^2≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt)).trans
      (mul_le_mul_of_nonneg_left (hPow 2) hT.le)
  have hZ : R41_zeroConst≤(Real.pi*halfNormalFloor)*T := by
    have K := (div_le_iff₀ hP).mp ((show R41_zeroConst/(Real.pi*halfNormalFloor)≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt)
    linarith only [K]
  have hG : 4*(L+|Real.log R40_prefactor|+1)*(1+Real.log T)≤M*T*θ^3 := by
    have H := (mul_le_mul_of_nonneg_right hBt (show 0≤M*x^3 by positivity))
    have eq : B*(1+Real.log T)*(M*x^3) = 4*(L+|Real.log R40_prefactor|+1)*(1+Real.log T) := by
      unfold B
      field_simp [hM.ne',hx.ne']
    change B*(1+Real.log T)*(M*x^3)≤_ at H
    rw [eq] at H
    have J := mul_le_mul_of_nonneg_left (hPow 3) (show 0≤M*T by positivity)
    nlinarith only [H,J]
  have hResult := hClip a θ μ κ s N p hN hp ha (haμ.trans (by linarith)) hθ0 hθ166 hμ
    (by simpa only [one_mul] using haθ) hm0 hs hMatch hθE hDiv hTN
    ((show (16:ℝ)^6≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt)
    ((show (43:ℝ)^2≤A by unfold A; linarith only [A1,A2,A3,A4,A5,A6]).trans hAt) hZ h4 hSm hθC hG
  have eq : T*saddleMean a θ=r := by rw [hy]; field_simp
  simpa only [eq,T] using hResult

#print axioms R43_fixed_slope_interface_with_cap
end StrongMaximalEndpoint
