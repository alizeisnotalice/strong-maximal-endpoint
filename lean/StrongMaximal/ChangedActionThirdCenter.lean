import EdgeworthReference
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace StrongMaximalEndpoint

private noncomputable def edgeG4 (x : ℝ) : ℝ := (3-6*x^2+x^4)*edgeG x
private noncomputable def edgeG5 (x : ℝ) : ℝ := (-15*x+10*x^3-x^5)*edgeG x
private noncomputable def edgeG6 (x : ℝ) : ℝ := (-15+45*x^2-15*x^4+x^6)*edgeG x

private theorem edgeG3_deriv (x : ℝ) : HasDerivAt edgeG3 (edgeG4 x) x := by
  have h := (((hasDerivAt_id x).const_mul 3).sub ((hasDerivAt_id x).pow 3)).mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; rfl
  · simp [edgeG4,edgeG1]; ring

private theorem edgeG4_deriv (x : ℝ) : HasDerivAt edgeG4 (edgeG5 x) x := by
  have hp := ((hasDerivAt_const x (3:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul 6)).add
    ((hasDerivAt_id x).pow 4)
  have h := hp.mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; rfl
  · simp [edgeG5,edgeG1]; ring

private theorem edgeG5_deriv (x : ℝ) : HasDerivAt edgeG5 (edgeG6 x) x := by
  have hp := (((hasDerivAt_id x).const_mul (-15:ℝ)).add
      (((hasDerivAt_id x).pow 3).const_mul 10)).sub ((hasDerivAt_id x).pow 5)
  have h := hp.mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; rfl
  · simp [edgeG6,edgeG1]; ring

theorem edgeRef_third_center (κ : ℝ) :
    iteratedDeriv 3 (edgeRef κ) 0 = (5*κ/2)*edgeG 0 := by
  let f₁ := fun x => edgeG1 x-κ/6*edgeG4 x
  let f₂ := fun x => edgeG2 x-κ/6*edgeG5 x
  have h₁ : deriv (edgeRef κ) = f₁ := by
    funext x
    exact ((edgeG_hasDerivAt x).sub ((edgeG3_deriv x).const_mul (κ/6))).deriv
  have h₂ : deriv f₁ = f₂ := by
    funext x
    exact ((edgeG1_hasDerivAt x).sub ((edgeG4_deriv x).const_mul (κ/6))).deriv
  have h₃ : deriv f₂ 0 = edgeG3 0-κ/6*edgeG6 0 :=
    ((edgeG2_hasDerivAt 0).sub ((edgeG5_deriv 0).const_mul (κ/6))).deriv
  have he₂ : iteratedDeriv 2 (edgeRef κ) = f₂ := by
    change iteratedDeriv (1+1) (edgeRef κ) = f₂
    rw [iteratedDeriv_succ,iteratedDeriv_one,h₁,h₂]
  change iteratedDeriv (2+1) (edgeRef κ) 0 = _
  rw [iteratedDeriv_succ,he₂,h₃]
  simp [edgeG3,edgeG6]
  ring

#print axioms edgeRef_third_center
end StrongMaximalEndpoint
