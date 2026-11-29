import StrongMaximal.ChangedActionR43NoncontactPotential
import StrongMaximal.ChangedActionR43ReferenceNormJets

namespace StrongMaximalEndpoint
open Filter
open scoped Topology ContDiff

private theorem R43_sub_product_scaled_numeric (q f A₁ A₂ A₃ F₁ F₂ F₃ B₀ B₁ B₂ B₃ a₀ Q G₁ G₂ G₃ : ℝ)
    (hq : q≠0) (hf : f≠0) (hB : q*B₀=Q*a₀)
    (h₁ : G₁=A₁-(F₁*B₀+f*B₁))
    (h₂ : G₂=A₂-(F₂*B₀+2*F₁*B₁+f*B₂))
    (h₃ : G₃=A₃-(F₃*B₀+3*F₂*B₁+3*F₁*B₂+f*B₃)) :
    G₁/f=A₁/f-Q*a₀*(F₁/(q*f))-B₁ ∧
    G₂/(q*f)=A₂/(q*f)-Q*a₀*(F₂/(q^2*f))-2*(F₁/(q*f))*B₁-B₂/q ∧
    G₃/(q^2*f)=A₃/(q^2*f)-Q*a₀*(F₃/(q^3*f))-3*(F₂/(q^2*f))*B₁-
      3*(F₁/(q*f))*(B₂/q)-B₃/q^2 := by
  rw [← hB,h₁,h₂,h₃]
  constructor
  · field_simp [hq,hf] <;> ring
  constructor <;> field_simp [hq,hf] <;> ring

set_option maxHeartbeats 5700000 in
/-- Exact normalized G derivatives using B=U/f directly, so Q may vanish. -/
theorem R43_noncontact_gap_product (A F B G : ℝ→ℝ) (q Q floor : ℝ)
    (hA : ContDiffAt ℝ 3 A 0) (hF : ContDiffAt ℝ 3 F 0) (hB : ContDiffAt ℝ 3 B 0)
    (hq : q≠0) (hf : F 0≠0)
    (hEq : G=ᶠ[𝓝 0] fun u => A u-F u*B u-floor)
    (hVal : q*B 0=Q*(q*A 0/F 0)) :
    let a := fun j => q*iteratedDeriv j A 0/(q^j*F 0)
    let f := fun j => iteratedDeriv j F 0/(q^j*F 0)
    let b₁ := deriv B 0
    let b₂ := iteratedDeriv 2 B 0/q
    let b₃ := iteratedDeriv 3 B 0/q^2
    deriv G 0/F 0=a 1-Q*a 0*f 1-b₁ ∧
    iteratedDeriv 2 G 0/(q*F 0)=a 2-Q*a 0*f 2-2*f 1*b₁-b₂ ∧
    iteratedDeriv 3 G 0/(q^2*F 0)=a 3-Q*a 0*f 3-3*f 2*b₁-3*f 1*b₂-b₃ := by
  intro a f b₁ b₂ b₃
  let J := A-F*B
  have hFB : ContDiffAt ℝ 3 (F*B) 0 := hF.mul hB
  have hJ (j : ℕ) (hj₀ : 0< j) (hj : j≤3) :
      iteratedDeriv j G 0=iteratedDeriv j A 0-
        ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*iteratedDeriv i F 0*iteratedDeriv (j-i) B 0 := by
    have H : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
    rw [hEq.iteratedDeriv_eq j]
    change iteratedDeriv j (fun u => J u-floor) 0=_
    have e : (fun u => J u-floor)=fun u => -floor+J u := by funext u; ring
    rw [e,iteratedDeriv_const_add hj₀]
    unfold J
    rw [iteratedDeriv_sub (hA.of_le H) (hFB.of_le H),iteratedDeriv_mul (hF.of_le H) (hB.of_le H)]
  have h₁ := hJ 1 (by decide) (by decide)
  have h₂ := hJ 2 (by decide) (by decide)
  have h₃ := hJ 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,iteratedDeriv_one] at h₁ h₂ h₃
  have p₁ : deriv G 0=deriv A 0-(deriv F 0*B 0+F 0*deriv B 0) := by linarith only [h₁]
  have p₂ : iteratedDeriv 2 G 0=iteratedDeriv 2 A 0-
      (iteratedDeriv 2 F 0*B 0+2*deriv F 0*deriv B 0+F 0*iteratedDeriv 2 B 0) := by linarith only [h₂]
  have p₃ : iteratedDeriv 3 G 0=iteratedDeriv 3 A 0-
      (iteratedDeriv 3 F 0*B 0+3*iteratedDeriv 2 F 0*deriv B 0+
        3*deriv F 0*iteratedDeriv 2 B 0+F 0*iteratedDeriv 3 B 0) := by linarith only [h₃]
  have H := R43_sub_product_scaled_numeric q (F 0) (deriv A 0) (iteratedDeriv 2 A 0) (iteratedDeriv 3 A 0)
    (deriv F 0) (iteratedDeriv 2 F 0) (iteratedDeriv 3 F 0) (B 0) (deriv B 0) (iteratedDeriv 2 B 0)
    (iteratedDeriv 3 B 0) (q*A 0/F 0) Q (deriv G 0) (iteratedDeriv 2 G 0) (iteratedDeriv 3 G 0)
    hq hf hVal p₁ p₂ p₃
  have e₀ : a 0=q*A 0/F 0 := by simp [a]
  have e₁ : a 1=deriv A 0/F 0 := by unfold a; simp only [iteratedDeriv_one,pow_one]; field_simp [hq,hf]
  have e₂ : a 2=iteratedDeriv 2 A 0/(q*F 0) := by unfold a; field_simp [hq,hf]
  have e₃ : a 3=iteratedDeriv 3 A 0/(q^2*F 0) := by unfold a; field_simp [hq,hf]
  rw [e₀,e₁,e₂,e₃]
  simpa only [f,b₁,b₂,b₃,iteratedDeriv_one,pow_one] using H

#print axioms R43_noncontact_gap_product
end StrongMaximalEndpoint
