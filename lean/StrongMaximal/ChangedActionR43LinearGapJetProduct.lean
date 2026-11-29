import StrongMaximal.ChangedActionR43ActualDeficitNormJets
import StrongMaximal.ChangedActionR43LinearGapLedger
import StrongMaximal.ChangedActionR43ContactThirdBuffer

namespace StrongMaximalEndpoint
open Filter
open scoped ContDiff Topology

set_option maxHeartbeats 4700000 in
theorem R43_linear_gap_jet_product (A Q G : ℝ→ℝ) (q F floor : ℝ)
    (hA : ContDiffAt ℝ 3 A 0) (hQ : ContDiffAt ℝ 3 Q 0)
    (hq : q≠0) (hF : F≠0)
    (hEq : G=ᶠ[𝓝 0] fun u => (1-Q u)*A u-floor) :
    let s := 1-Q 0
    let a := fun j => q*iteratedDeriv j A 0/(q^j*F)
    let b := fun j => -iteratedDeriv j Q 0/q^j
    ContDiffAt ℝ 3 G 0 ∧
    deriv G 0/F=s*a 1+b 1*a 0 ∧
    iteratedDeriv 2 G 0/(q*F)=s*a 2+2*b 1*a 1+b 2*a 0 ∧
    iteratedDeriv 3 G 0/(q^2*F)=s*a 3+3*b 1*a 2+3*b 2*a 1+b 3*a 0 := by
  intro s a b
  let D := fun u => 1-Q u
  let J := D*A
  have hD : ContDiffAt ℝ 3 D 0 := contDiffAt_const.sub hQ
  have hJ : ContDiffAt ℝ 3 J 0 := hD.mul hA
  have hG : ContDiffAt ℝ 3 G 0 := (hJ.sub contDiffAt_const).congr_of_eventuallyEq hEq
  have eJ (j : ℕ) (hj₀ : 0< j) (hj : j≤3) :
      iteratedDeriv j G 0=∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*
      iteratedDeriv i D 0*iteratedDeriv (j-i) A 0 := by
    have H : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
    rw [hEq.iteratedDeriv_eq j]
    change iteratedDeriv j (fun u => J u-floor) 0=_
    have ei : (fun u => J u-floor)=(fun u => -floor+J u) := by funext u; ring
    rw [ei,iteratedDeriv_const_add hj₀]
    exact iteratedDeriv_mul (hD.of_le H) (hA.of_le H)
  have D0 : D 0=s := rfl
  have eD (j : ℕ) (hj₀ : 0< j) : iteratedDeriv j D 0= -iteratedDeriv j Q 0 := by
    have eq : D=fun u => (1:ℝ)+(-1)*Q u := by funext u; unfold D; ring
    rw [eq,iteratedDeriv_const_add hj₀,iteratedDeriv_const_mul_field,neg_one_mul]
  have e1 := eJ 1 (by decide) (by decide)
  have e2 := eJ 2 (by decide) (by decide)
  have e3 := eJ 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,D0,
    eD 1 (by decide),eD 2 (by decide),eD 3 (by decide)] at e1 e2 e3
  refine ⟨hG,?_,?_,?_⟩
  · rw [e1]
    unfold a b
    simp only [pow_zero,one_mul,pow_one,iteratedDeriv_zero,iteratedDeriv_one]
    field_simp [hq,hF] <;> ring
  · rw [e2]
    unfold a b
    simp only [pow_zero,one_mul,pow_one,iteratedDeriv_zero,iteratedDeriv_one]
    field_simp [hq,hF] <;> ring
  · rw [e3]
    unfold a b
    simp only [pow_zero,one_mul,pow_one,iteratedDeriv_zero,iteratedDeriv_one]
    field_simp [hq,hF] <;> ring

#print axioms R43_linear_gap_jet_product
end StrongMaximalEndpoint
