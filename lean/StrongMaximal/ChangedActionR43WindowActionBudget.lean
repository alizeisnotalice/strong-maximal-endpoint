import StrongMaximal.ChangedActionR43UniformPhysicalShortWindow
import StrongMaximal.ChangedActionR43MatchedAllAction

namespace StrongMaximalEndpoint

/-- A uniform positive slope scale holds in both branches. The contact
denominator cannot consume the final q because T q³ remains bounded. -/
theorem R43_current_contact_or_noncontact_slope
    (T q ν Q U : ℝ) (hT : 0<T) (hq : 0<q) (hq' : q ≤ 1)
    (hv : 0<ν) (hv' : ν ≤ 10) (hQ₀ : 0 ≤ Q) (hQ₁ : Q ≤ 1)
    (hU : 0 ≤ U) (hU' : T*q^3 ≤ U^3) (hk : 1 ≤ T*ν*q^2) :
    let K := T*ν*q^2
    let d := if (1/2:ℝ) ≤ Q then Q/K else 0
    let H := 1-Q+d
    q/(20*(U^3+1)) ≤ H ∧ H ≤ 1 := by
  intro K d H
  have hk₀ : 0<K := by unfold K; positivity
  have hBase : 0<20*(U^3+1) := by positivity
  by_cases h : (1/2:ℝ) ≤ Q
  · have hd : d=Q/K := by unfold d; rw [if_pos h]
    have hA : q/(20*(U^3+1)) ≤ d := by
      rw [hd]
      apply (le_div_iff₀ hk₀).2
      rw [show q/(20*(U^3+1))*K=q*K/(20*(U^3+1)) by ring]
      apply (div_le_iff₀ hBase).2
      have J := mul_le_mul_of_nonneg_right hv' (show 0 ≤ T*q^3 by positivity)
      have J' := mul_le_mul_of_nonneg_left hU' (show (0:ℝ) ≤ 10 by norm_num)
      have J'' := mul_le_mul_of_nonneg_right h (show 0 ≤ 20*(U^3+1) by positivity)
      unfold K
      nlinarith only [J,J',J'',pow_nonneg hU 3]
    have hB : d ≤ Q := by
      rw [hd]
      exact (div_le_iff₀ hk₀).2 (le_mul_of_one_le_right hQ₀ hk)
    exact ⟨hA.trans (by unfold H; linarith only [hQ₁]),by unfold H; linarith only [hB]⟩
  · have he : d=0 := if_neg h
    have hA : q/(20*(U^3+1)) ≤ 1/2 :=
      (div_le_iff₀ hBase).2 (by nlinarith only [hq',pow_nonneg hU 3])
    exact ⟨hA.trans (by unfold H; rw [he]; linarith only [lt_of_not_ge h]),
      by unfold H; rw [he]; linarith only [hQ₀]⟩

set_option maxHeartbeats 9500000 in
/-- Taking the window to be 128 log T leaves an explicit T⁻¹⁴ tail
after normalization by q times the Taylor-anchor slope. -/
theorem R43_action_moment_budget_time (T f q c S V D C P : ℝ)
    (hT : 1 ≤ T) (hf : 0<f) (hq : 0<q) (hq' : q ≤ 1) (hSq : 1 ≤ T*q^2)
    (hc : 0<c) (hS : c*f*q ≤ S) (hS' : S ≤ 4*f)
    (hD : |D| ≤ 10*q*S) (hV : |V| ≤ 10*C*T*f) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    let L := 128*Real.log T
    let W := C*T*f*Real.exp (-L/8)
    let J := 8*(1900*q^2*S)*P+W+
      8*P*(|V|+7*|S|+44*|D|)*Real.exp (-L/8)
    let K := (C+8*P*(10*C+1788))/c
    J ≤ (15200*P*q+K/T^14)*(q*S) := by
  intro L W J K
  have hT₀ : 0<T := by linarith only [hT]
  have hS₀ : 0<S := (by positivity : 0<c*f*q).trans_le hS
  have he : Real.exp (-L/8)=1/T^16 := by
    unfold L
    rw [show -(128*Real.log T)/8= -(16*Real.log T) by ring,
      Real.exp_neg,show (16:ℝ)=((16:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hT₀,one_div]
  have hD' : |D| ≤ 40*f := by
    refine hD.trans ?_
    have H := mul_le_mul_of_nonneg_right hq' hS₀.le
    linarith only [H,hS']
  have hV' : |V|+7*|S|+44*|D| ≤ (10*C+1788)*T*f := by
    rw [abs_of_pos hS₀]
    have H := mul_le_mul_of_nonneg_right hT hf.le
    nlinarith only [hV,hS',hD',H]
  have hW₁ := mul_le_mul_of_nonneg_left hV' (show 0 ≤ 8*P by positivity)
  have hs : c*f ≤ T*(q*S) := by
    have H := mul_le_mul_of_nonneg_left hS (show 0 ≤ T*q by positivity)
    have H' := mul_le_mul_of_nonneg_left hSq (show 0 ≤ c*f by positivity)
    nlinarith only [H,H']
  let B := C+8*P*(10*C+1788)
  have hB : 0 ≤ B := by unfold B; positivity
  have hs' : f ≤ (T/c)*(q*S) := by
    have e : (T/c)*(q*S)=T*(q*S)/c := by ring
    rw [e]
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hs)
  have hExp : B*T*f*Real.exp (-L/8) ≤ (K/T^14)*(q*S) := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (show 0 ≤ B*T by positivity))
      (Real.exp_nonneg (-L/8))
    rw [he] at H
    refine (le_of_eq ?_).trans (H.trans_eq ?_)
    · rw [he]
    · unfold K B
      field_simp [hT₀.ne',hc.ne'] <;> ring
  have hPoly : W+8*P*(|V|+7*|S|+44*|D|)*Real.exp (-L/8) ≤ B*T*f*Real.exp (-L/8) := by
    unfold W
    have H := mul_le_mul_of_nonneg_right hW₁ (Real.exp_nonneg (-L/8))
    refine (add_le_add le_rfl H).trans_eq ?_
    unfold B
    ring
  unfold J
  rw [add_assoc]
  calc
    _ ≤ 8*(1900*q^2*S)*P+(K/T^14)*(q*S) :=
      add_le_add (le_refl (8*(1900*q^2*S)*P)) (hPoly.trans hExp)
    _ = (15200*P*q+K/T^14)*(q*S) := by ring

#print axioms R43_current_contact_or_noncontact_slope
#print axioms R43_action_moment_budget_time
end StrongMaximalEndpoint
