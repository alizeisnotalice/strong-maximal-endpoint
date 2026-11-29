import StrongMaximal.ChangedActionR43WindowJetRescale

namespace StrongMaximalEndpoint
open Set

set_option maxHeartbeats 8500000 in
/-- Once the three normalized jets use the current f and q, extract all
local Taylor bounds at the actual matched-action anchor. -/
theorem R43_physical_window_jet_budgets (G : ℝ→ℝ) (r L a f q s d e : ℝ)
    (ha : 0 ≤ a) (haL : a ≤ L) (hf : 0<f) (hq : 0<q)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hH : 0<s+d) (he : 0 ≤ e) (he' : e ≤ 1/4) :
    let I := Icc (r-L) r
    let S := deriv G (r-a)
    let D := deriv (deriv G) (r-a)
    let R := ((1+2*e)^2/(1-2*e))*(s+12*d)
    (∀ x∈I, |deriv G x/f-(s+3*d)| ≤ e*(s+d) ∧
      |deriv (deriv G) x/(q*f)-(s+6*d)| ≤ e*(s+d) ∧
      ∃ Z : ℝ, HasDerivAt (deriv (deriv G)) Z x ∧ |Z/(q^2*f)| ≤ 1400*(s+d)) →
    0<S ∧ (3/4)*f*(s+d) ≤ S ∧ S ≤ 4*f*(s+d) ∧ |D| ≤ 10*q*S ∧
    D^2/S ≤ R*(f*q^2) ∧
    (∀ x∈I, |deriv (deriv G) x| ≤ 10*q*S) ∧
    (∀ x∈I, ∃ Z, HasDerivAt (deriv (deriv G)) Z x ∧ |Z| ≤ 1900*q^2*S) := by
  intro I S D R H
  have haI : r-a∈I := ⟨sub_le_sub_left haL _,sub_le_self _ ha⟩
  have hp : 0<q*f := mul_pos hq hf
  have hp' : 0<q^2*f := mul_pos (sq_pos_of_pos hq) hf
  have h₁ := H (r-a) haI
  obtain ⟨Z,hZd,hZ⟩ := h₁.2.2
  obtain ⟨hL,hU,hM,_,hPos,hR⟩ := R43_window_contact_deriv_numeric s d e (S/f) (D/(q*f)) (Z/(q^2*f))
    hs hd hH he he' h₁.1 h₁.2.1 hZ
  have hS : 0<S := by simpa only [zero_mul] using (lt_div_iff₀ hf).1 hPos
  have hSL : (3/4)*f*(s+d) ≤ S := ((show (3/4)*f*(s+d)=(3/4)*(s+d)*f by ring).le).trans
    ((le_div_iff₀ hf).1 hL)
  have hSU : S ≤ 4*f*(s+d) := ((div_le_iff₀ hf).1 hU).trans_eq (by ring)
  have hIneq : D^2/S ≤ R*(f*q^2) := by
    have e' : (D/(q*f))^2/(S/f)=(D^2/S)/(f*q^2) := by
      field_simp [hq.ne',hf.ne',hS.ne'] <;> ring
    rw [e'] at hR
    exact (div_le_iff₀ (by positivity : 0<f*q^2)).1 hR
  have hSec (x : ℝ) (hx : x∈I) : |deriv (deriv G) x| ≤ 10*q*S := by
    obtain ⟨hX,hY,Z,hZ,hZb⟩ := H x hx
    have J := (R43_window_contact_deriv_numeric s d e (deriv G x/f) (deriv (deriv G) x/(q*f))
      (Z/(q^2*f)) hs hd hH he he' hX hY hZb).2.2.1
    rw [abs_div,abs_of_pos hp] at J
    have K := (div_le_iff₀ hp).1 J
    have K' := mul_le_mul_of_nonneg_left hSL (show 0 ≤ 10*q by positivity)
    have K₀ := mul_nonneg (mul_nonneg hq.le hf.le) hH.le
    nlinarith only [K,K',K₀]
  refine ⟨hS,hSL,hSU,hSec _ haI,hIneq,hSec,?_⟩
  intro x hx
  obtain ⟨Z,hZD,hZb⟩ := (H x hx).2.2
  rw [abs_div,abs_of_pos hp'] at hZb
  have K := (div_le_iff₀ hp').1 hZb
  have K' := mul_le_mul_of_nonneg_left hSL (show 0 ≤ 1900*q^2 by positivity)
  have K₀ := mul_nonneg (mul_nonneg (sq_nonneg q) hf.le) hH.le
  exact ⟨Z,hZD,by nlinarith only [K,K',K₀]⟩

#print axioms R43_physical_window_jet_budgets
end StrongMaximalEndpoint
