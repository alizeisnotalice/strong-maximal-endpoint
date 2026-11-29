import StrongMaximal.ChangedActionR43WindowRelativeScales
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6200000 in
theorem R43_recenter_actual_local_derivatives (G : ℝ→ℝ) (x : ℝ)
    (hG : ContDiffAt ℝ 3 (fun u => G (x+u)) 0) :
    ContDiffAt ℝ 3 G x ∧
    deriv (fun u => G (x+u)) 0=deriv G x ∧
    iteratedDeriv 2 (fun u => G (x+u)) 0=deriv (deriv G) x ∧
    iteratedDeriv 3 (fun u => G (x+u)) 0=deriv (deriv (deriv G)) x := by
  have hC : ContDiffAt ℝ 3 G x := by
    have h := (show ContDiffAt ℝ 3 (fun u => G (x+u)) (x-x) by simpa only [sub_self] using hG)
    have H := h.comp x (f:=fun y : ℝ => y-x) (by fun_prop)
    have e : (fun u => G (x+u)) ∘ (fun y : ℝ => y-x)=G := by
      funext y
      simp only [Function.comp_apply]
      rw [show x+(y-x)=y by ring]
    rw [e] at H
    exact H
  have H1 : deriv (fun u => G (x+u)) 0=deriv G x := by
    simp only [deriv_comp_const_add,add_zero]
  have H2 : iteratedDeriv 2 (fun u => G (x+u)) 0=deriv (deriv G) x := by
    simp only [iteratedDeriv_comp_const_add,add_zero]
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have H3 : iteratedDeriv 3 (fun u => G (x+u)) 0=deriv (deriv (deriv G)) x := by
    simp only [iteratedDeriv_comp_const_add,add_zero]
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,
      show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  exact ⟨hC,H1,H2,H3⟩

theorem R43_noncontact_jets_to_current (Q Q' e ε X Y Z : ℝ)
    (hq : Q ≤ 1/2) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hQ : |Q'-Q| ≤ ε) (hX : |X-(1-Q')| ≤ 5*e)
    (hY : |Y-(1-Q')| ≤ 9*e) (hZ : |Z| ≤ 18) :
    let s := 1-Q
    let E := 2*(9*e+ε)
    |X-(s+3*0)| ≤ E*(s+0) ∧
    |Y-(s+6*0)| ≤ E*(s+0) ∧ |Z| ≤ 700*(s+0) := by
  intro s E
  have hs : 1/2 ≤ s := by unfold s; linarith only [hq]
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ E by unfold E; positivity)
  have hr (U : ℝ) (hU : |U-(1-Q')| ≤ 9*e) : |U-s| ≤ E*s := by
    have ee : U-s=(U-(1-Q'))-(Q'-Q) := by unfold s; ring
    rw [ee]
    have A := (abs_sub _ _).trans (add_le_add hU hQ)
    unfold E at h
    nlinarith only [A,h]
  simpa only [mul_zero,add_zero] using
    And.intro (hr X (hX.trans (by linarith only [he])))
      (And.intro (hr Y hY) (show |Z| ≤ 700*s by linarith only [hZ,hs]))

/-- One-point factor cancellations for all derivative orders. -/
theorem R43_local_jet_factors (G : ℝ→ℝ) (x f f' q q' : ℝ)
    (hf : 0<f) (hf' : 0<f') (hq : 0<q) (hq' : 0<q') :
    let F := f'/f
    let P := q'/q
    let X := deriv G x/f'
    let Y := deriv (deriv G) x/(q'*f')
    let Z := deriv (deriv (deriv G)) x/(q'^2*f')
    F*X=deriv G x/f ∧ F*P*Y=deriv (deriv G) x/(q*f) ∧
      F*P^2*Z=deriv (deriv (deriv G)) x/(q^2*f) := by
  intro F P X Y Z
  refine ⟨?_,?_,?_⟩ <;> dsimp [F,P,X,Y,Z] <;>
    field_simp [hf.ne',hf'.ne',hq.ne',hq'.ne'] <;> ring

#print axioms R43_recenter_actual_local_derivatives
#print axioms R43_noncontact_jets_to_current
#print axioms R43_local_jet_factors
end StrongMaximalEndpoint
