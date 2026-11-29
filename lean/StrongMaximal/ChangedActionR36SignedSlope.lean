import StrongMaximal.ChangedActionR36LeftSaddle

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R36_signed_reachable_slope (a μ θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ)) (hθ : θ≤3/64)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let σ := max 0 θ
    let S := tiltedStandardDeviation a σ t
    let G := (R41_densityConst 0/R41_zeroTiltFloorConst)*((σ+2/S)/(1-σ))
    let H := G+1/(N:ℝ)
    let v := fun x => (referencePayoff a N t x).toReal
    0 ≤ H ∧ ∀ w, 0 ≤ w → |deriv v (r-w)| ≤ H*v (r-w)*Real.exp (w/16) := by
  intro t r σ S G H v
  have hs : 0 ≤ σ := le_max_left _ _
  have hs' : σ≤3/64 := max_le (by norm_num) hθ
  have hs12 : σ≤1/12 := hs'.trans (by norm_num)
  have hS : 0 < S := tiltedStandardDeviation_pos a σ (by unfold t; omega) (by linarith)
  have hg : 0 ≤ G := by
    unfold G R41_densityConst
    have d : 0 < 1-σ := by linarith
    positivity [R41_zeroTiltFloorConst_pos]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨hH,?_⟩
  intro w hw
  have hv : 0 < v (r-w) := (R36_reference_toReal_finite a hN t (r-w)).1
  have he₀ : 1≤Real.exp (w/16) := Real.one_le_exp_iff.mpr (by positivity)
  have he₁ : Real.exp (σ*w)≤Real.exp (w/16) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hs' hw,hw])
  have h : |deriv v (r-w)|/v (r-w)≤G*Real.exp (w/16)+1/(N:ℝ) := by
    by_cases hsign : 0 ≤ θ
    · have hb := R36_positive_slope_at_reachable a μ θ hN (p:=p) hp ha ha' hμ hsign
        (by linarith) hCut hSkew hErr w hw
      have e : σ=θ := max_eq_right hsign
      change |deriv v (r-w)|/v (r-w)≤
        (R41_densityConst 0/R41_zeroTiltFloorConst)*
        ((θ+2/tiltedStandardDeviation a θ t)/(1-θ))*Real.exp (θ*w)+1/(N:ℝ) at hb
      have hb' : |deriv v (r-w)|/v (r-w)≤G*Real.exp (σ*w)+1/(N:ℝ) := by
        unfold G S
        rw [e]
        exact hb
      exact hb'.trans (add_le_add (mul_le_mul_of_nonneg_left he₁ hg) le_rfl)
    · have hθ₀ : θ≤0 := (lt_of_not_ge hsign).le
      have e : σ=0 := max_eq_left hθ₀
      let r₀ := (t:ℝ)*saddleMean a 0
      let z := r₀-(r-w)
      have hm := R36_saddle_mean_mono a (show θ∈Iio 1 from hθ₀.trans_lt zero_lt_one)
        (show (0:ℝ)∈Iio 1 from (zero_lt_one : (0:ℝ)<1)) hθ₀
      have hz : 0 ≤ z := by
        have H := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) t)
        unfold z r₀ r
        linarith only [H,hw]
      have hb := R36_positive_slope_at_reachable a μ 0 hN (p:=p) hp ha ha' hμ le_rfl
        (by norm_num) hCut hSkew hErr z hz
      change |deriv v (r₀-z)|/v (r₀-z)≤_ at hb
      rw [show r₀-z=r-w by unfold z; ring] at hb
      have hb' : |deriv v (r-w)|/v (r-w)≤G+1/(N:ℝ) := by
        unfold G S
        rw [e]
        simpa only [zero_mul,Real.exp_zero,mul_one] using hb
      exact hb'.trans (add_le_add ((mul_one G).symm.trans_le (mul_le_mul_of_nonneg_left he₀ hg)) le_rfl)
  have h1 : 1/(N:ℝ)≤(1/(N:ℝ))*Real.exp (w/16) :=
    (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left he₀ (by positivity))
  have hb := h.trans (add_le_add le_rfl h1)
  have hb' : |deriv v (r-w)|/v (r-w)≤H*Real.exp (w/16) := by simpa only [H,add_mul] using hb
  exact ((div_le_iff₀ hv).mp hb').trans_eq (by ring)

#print axioms R36_signed_reachable_slope
end StrongMaximalEndpoint
