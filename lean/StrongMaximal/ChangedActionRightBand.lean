import StrongMaximal.ChangedActionBellmanAllKernel

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1200000 in
/-- Right moderate deviations: only small tilt and a single lower
width gate are needed, and all constants are horizon-independent. -/
theorem R41_actual_right_band (α S K₀ : ℝ)
    (hα : 1<α) (hS : 0≤S) (hK₀ : 0≤K₀) :
    ∃ ε A : ℝ, 0<ε ∧ 0<A ∧
    ∀ (a c θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤μ → 0≤c → 0<θ → θ≤ε → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ →
      A*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      (∫⁻ z,R41_expPhasePayoff a (matchedEll a) α s N t (r-z) ∂incrementLaw c) <
        R41_expPhasePayoff a (matchedEll a) α s N (t+1) r := by
  obtain ⟨G,B,C,E,hG,hB,hC,hE,hStep⟩ :=
    R41_actual_all_actions_bellman α S (2*K₀) K₀ hα hS (by positivity) hK₀
  have hD : 0<Real.pi*halfNormalFloor := mul_pos Real.pi_pos halfNormalFloor_pos
  let U := 1+E+5*B+C
  let ε := (1/200:ℝ)/U
  let A := 4+G+(16:ℝ)^6+(43:ℝ)^2+R41_zeroConst/(Real.pi*halfNormalFloor)+20+
    96*R41_payoffConst*changedActionMomentConst
  have hZ : 0≤R41_zeroConst := by unfold R41_zeroConst; positivity [R41_geomConst_nonneg 1]
  have hP := R41_payoffConst_nonneg
  have hM := changedActionMomentConst_pos.le
  have hLM : 0≤96*R41_payoffConst*changedActionMomentConst := by positivity
  have hZD : 0≤R41_zeroConst/(Real.pi*halfNormalFloor) := div_nonneg hZ hD.le
  have hU : 0<U := by unfold U; positivity
  have hA : 0<A := by unfold A; positivity
  refine ⟨ε,A,by unfold ε; positivity,hA,?_⟩
  intro a c θ μ s N n hN ha0 haμ hc hθ hε hn hNn hs hs0 hsS hμ hax hWidth t r
  let T := (t:ℝ)
  have hT1 : 1≤T := by dsimp [T,t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hT : 0<T := by linarith
  have hz := Real.log_nonneg hT1
  have hScale : θ*U≤1/200 := (le_div_iff₀ hU).mp hε
  have hθ200 : θ≤1/200 := by
    have h := mul_le_mul_of_nonneg_left (show 1≤U by unfold U; linarith) hθ.le
    nlinarith only [h,hScale]
  have hθ1 : θ≤1 := by linarith
  have hθ2 : θ^2≤θ := by nlinarith only [mul_le_mul_of_nonneg_left hθ1 hθ.le]
  have hUE : E*θ≤1 := by
    have h := mul_le_mul_of_nonneg_right (show E≤U by unfold U; linarith) hθ.le
    nlinarith only [h,hScale]
  have hUB : (5*B)*θ^2≤1/6 := by
    have h := mul_le_mul_of_nonneg_right (show 5*B≤U by unfold U; linarith) hθ.le
    have j := mul_le_mul_of_nonneg_left hθ2 (show 0≤5*B by positivity)
    nlinarith only [h,j,hScale]
  have hUC : C*θ^2≤((11/12:ℝ)*(1/4))/2 := by
    have h := mul_le_mul_of_nonneg_right (show C≤U by unfold U; linarith) hθ.le
    have j := mul_le_mul_of_nonneg_left hθ2 hC
    nlinarith only [h,j,hScale]
  have hW' : A≤T*θ^2 := by
    have H := mul_le_mul_of_nonneg_left (show 1≤1+Real.log T by linarith) hA.le
    exact (by simpa only [mul_one] using H : A≤A*(1+Real.log T)).trans hWidth
  have hWS : T*θ^2≤T*θ := mul_le_mul_of_nonneg_left hθ2 hT.le
  have hWL : T*θ≤T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ1 hT.le
  have h000 (X : ℝ) (hx : X≤A) : X≤T := hx.trans (hW'.trans (hWS.trans hWL))
  have hW₄ : 4*(1+Real.log T)≤T*θ^2 :=
    (mul_le_mul_of_nonneg_right (show 4≤A by unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6,sq_nonneg (43:ℝ)])
      (by linarith)).trans hWidth
  have hm : 0<μ := by linarith [Real.exp_pos (-μ)]
  have hμ2 : μ≤2 := by
    have hh := Real.exp_le_exp.mpr (neg_nonpos.mpr hm.le)
    rw [Real.exp_zero] at hh
    linarith
  have hb : 0≤actionMean a-a := by
    have hg : Real.exp (-μ)≤Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have hb' : a≤1+Real.exp (-a) := by linarith
    have he : actionMean a-a = actionP a*Real.exp a*(1+Real.exp (-a)-a) := by
      unfold actionMean actionP
      rw [Real.exp_neg]
      field_simp [show Real.exp a≠0 from (Real.exp_pos _).ne']
      <;> ring
    rw [he]
    exact mul_nonneg (by positivity [actionP_pos a]) (sub_nonneg.mpr hb')
  have hmA : actionMean a≤μ := mean_action_le_mu hμ a
  have haA : μ-a≤K₀*θ := by rwa [abs_of_nonpos (sub_nonpos.mpr haμ),neg_sub] at hax
  have hMatch : |saddleMean a 0-matchedEll a|≤ (2*K₀)*θ := by
    have hz : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
    rw [hz,matchedEll,show actionMean a-(2*a-actionMean a)=2*(actionMean a-a) by ring,
      abs_of_nonneg (by positivity)]
    nlinarith only [hmA,haA]
  have hZ0 : R41_zeroConst≤(Real.pi*halfNormalFloor)*T := by
    have hx := h000 (R41_zeroConst/(Real.pi*halfNormalFloor)) (by
      unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6,sq_nonneg (43:ℝ)])
    exact ((div_le_iff₀ hD).mp hx).trans_eq (mul_comm _ _)
  exact hStep a c (matchedEll a) θ μ s N n hN ha0 (haμ.trans (hμ2.trans (by norm_num))) hc hθ
    (by linarith) hn hNn (by linarith) rfl hb hUE hs hs0 hsS hm.le hμ hax hMatch
    (h000 _ (by unfold A; linarith [sq_nonneg (43:ℝ)]))
    (h000 _ (by unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6]))
    hZ0 hW₄ ((show G≤A by unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6,sq_nonneg (43:ℝ)]).trans hW')
    ((show 20≤A by unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6,sq_nonneg (43:ℝ)]).trans (hW'.trans hWS))
    ((show 96*R41_payoffConst*changedActionMomentConst≤A by unfold A; linarith [pow_nonneg (by norm_num : (0:ℝ)≤16) 6,sq_nonneg (43:ℝ)]).trans (hW'.trans hWS))
    hUB hUC

#print axioms R41_actual_right_band
end StrongMaximalEndpoint
