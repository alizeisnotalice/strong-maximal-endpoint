import StrongMaximal.ChangedActionTiltOuterAmplitude

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped ContDiff Topology

theorem R41_iterated_cexp_jets {W : ℝ→ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hW : ContDiffOn ℝ ⊤ W S) {θ : ℝ} (hθ : θ∈S) :
    deriv (fun t => Complex.exp (W t)) θ = deriv W θ*Complex.exp (W θ) ∧
    iteratedDeriv 2 (fun t => Complex.exp (W t)) θ =
      (iteratedDeriv 2 W θ+(deriv W θ)^2)*Complex.exp (W θ) ∧
    iteratedDeriv 3 (fun t => Complex.exp (W t)) θ =
      (iteratedDeriv 3 W θ+3*deriv W θ*iteratedDeriv 2 W θ+(deriv W θ)^3)*Complex.exp (W θ) := by
  let A := deriv W
  let B := iteratedDeriv 2 W
  let Z := fun t => Complex.exp (W t)
  let Z₁ := fun t => A t*Z t
  let Z₂ := fun t => (B t+(A t)^2)*Z t
  have hA : ContDiffOn ℝ ⊤ A S := hW.deriv_of_isOpen hS le_top
  have hB : ContDiffOn ℝ ⊤ B S := by
    unfold B
    change ContDiffOn ℝ ⊤ (iteratedDeriv (1+1) W) S
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact hA.deriv_of_isOpen hS le_top
  have h_A (t : ℝ) (ht : t∈S) : HasDerivAt A (B t) t := by
    unfold B
    change HasDerivAt A (iteratedDeriv (1+1) W t) t
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (((hA t ht).contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have h_B (t : ℝ) (ht : t∈S) : HasDerivAt B (iteratedDeriv 3 W t) t := by
    change HasDerivAt B (iteratedDeriv (2+1) W t) t
    rw [iteratedDeriv_succ]
    exact (((hB t ht).contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hZ (t : ℝ) (ht : t∈S) : HasDerivAt Z (Z₁ t) t := by
    have h := (((hW t ht).contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.cexp
    convert h using 1
    unfold Z₁ A Z
    ring
  have hZ₁ (t : ℝ) (ht : t∈S) : HasDerivAt Z₁ (Z₂ t) t := by
    convert (h_A t ht).mul (hZ t ht) using 1
    unfold Z₂ Z₁
    ring
  have hZ₂ (t : ℝ) (ht : t∈S) :
      HasDerivAt Z₂
        ((iteratedDeriv 3 W t+3*A t*B t+(A t)^3)*Z t) t := by
    have h := ((h_B t ht).add ((h_A t ht).pow 2)).mul (hZ t ht)
    convert h using 1
    unfold Z₁
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.add_apply,Pi.pow_apply]
    ring
  have eq1 (t : ℝ) (ht : t∈S) : deriv Z t=Z₁ t := (hZ t ht).deriv
  have eq2 (t : ℝ) (ht : t∈S) : iteratedDeriv 2 Z t=Z₂ t := by
    have H : ∀ᶠ u in 𝓝 t, u∈S := hS.mem_nhds ht
    have h : deriv Z =ᶠ[𝓝 t] Z₁ := H.mono (fun u hu => eq1 u hu)
    change iteratedDeriv (1+1) Z t=_
    rw [iteratedDeriv_succ,iteratedDeriv_one,h.deriv_eq]
    exact (hZ₁ t ht).deriv
  refine ⟨eq1 θ hθ,eq2 θ hθ,?_⟩
  have H : ∀ᶠ u in 𝓝 θ, u∈S := hS.mem_nhds hθ
  have h : iteratedDeriv 2 Z =ᶠ[𝓝 θ] Z₂ := H.mono (fun u hu => eq2 u hu)
  change iteratedDeriv (2+1) Z θ = _
  rw [iteratedDeriv_succ,h.deriv_eq]
  exact (hZ₂ θ hθ).deriv

theorem R41_outerPhase_bound :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ u : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j≤3 →
      ‖iteratedDeriv j (R41_outerPhase a u) θ‖≤C*(1+|u|)^3 := by
  obtain ⟨K,hK,hJ⟩ := R41_outerMean_posterior_bounds
  refine ⟨5*K^3,by nlinarith [one_le_pow₀ (n:=3) hK],?_⟩
  intro a θ u j ha hθ0 hθ1 hj
  let Y := fun t => (saddleMean a t:ℂ)
  let X := -((u:ℂ)*Complex.I)
  let W := fun t => X*Y t
  let E := fun t => Complex.exp (W t)
  let B := K*(1+|u|)
  have hK0 : 0≤K := by linarith
  have hB : 1≤B := by unfold B; nlinarith [abs_nonneg u,mul_nonneg hK0 (abs_nonneg u)]
  have hB0 : 0≤B := by linarith
  have h23 : B^2≤B^3 := pow_le_pow_right₀ hB (by decide)
  have h13 : B≤B^3 := by simpa only [pow_one] using pow_le_pow_right₀ hB (show (1:ℕ)≤3 by decide)
  have hW : ContDiffOn ℝ ⊤ W (Iio 1) := by
    intro t ht
    have hm : (a,(t,0))∈R41_jointDomain := ht
    have hv := (R41_joint_spectral_base (a,(t,0)) hm).2.2.1
    have hc := (Complex.ofRealCLM.contDiff.contDiffAt.comp (a,(t,0)) hv)
    have hL : ContDiffAt ℝ ⊤ (fun q : ℝ => (a,(q,(0:ℝ)))) t := by fun_prop
    have hY : ContDiffAt ℝ ⊤ Y t := hc.comp t hL
    exact (contDiffAt_const.mul hY).contDiffWithinAt
  have hθ : θ∈Iio (1:ℝ) := hθ1.trans_lt (by norm_num : (1:ℝ)/12<1)
  have hEq : R41_outerPhase a u = E := by
    funext t
    unfold R41_outerPhase E W X Y
    congr 1
    ring
  have hE : ‖E θ‖=1 := by
    rw [← hEq]
    simp [R41_outerPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hX : ‖X‖=|u| := by
    unfold X
    rw [norm_neg,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  have hw (k : ℕ) (hk : k≤3) : ‖iteratedDeriv k W θ‖≤B := by
    unfold W
    rw [iteratedDeriv_const_mul_field,norm_mul,hX]
    have h := (hJ a θ k ha hθ0 hθ1 hk).1
    change ‖iteratedDeriv k Y θ‖≤K at h
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg u)
    unfold B
    nlinarith only [hh,hK]
  have h1 := hw 1 (by decide)
  rw [iteratedDeriv_one] at h1
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  obtain ⟨e1,e2,e3⟩ := R41_iterated_cexp_jets isOpen_Iio hW hθ
  change deriv E θ=_ at e1
  change iteratedDeriv 2 E θ=_ at e2
  change iteratedDeriv 3 E θ=_ at e3
  have hB3 : 1≤B^3 := one_le_pow₀ hB
  have h : ‖iteratedDeriv j E θ‖≤5*B^3 := by
    interval_cases j
    · rw [iteratedDeriv_zero,hE]
      linarith
    · rw [iteratedDeriv_one,e1,norm_mul,hE,mul_one]
      linarith
    · rw [e2,norm_mul,hE,mul_one]
      have hh := (norm_add_le (iteratedDeriv 2 W θ) ((deriv W θ)^2))
      rw [norm_pow] at hh
      have hd := pow_le_pow_left₀ (norm_nonneg (deriv W θ)) h1 2
      linarith
    · rw [e3,norm_mul,hE,mul_one]
      let p := deriv W θ
      let q := iteratedDeriv 2 W θ
      let r := iteratedDeriv 3 W θ
      have hq : ‖(3:ℂ)*p*q‖≤3*B^2 := by
        rw [norm_mul,norm_mul,pow_two]
        have hc : ‖(3:ℂ)‖=3 := by norm_num
        rw [hc]
        have hh := mul_le_mul h1 h2 (norm_nonneg _) hB0
        nlinarith only [hh]
      have ha' : ‖p^3‖≤B^3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 _
      have hn := (norm_add_le (r+3*p*q) (p^3)).trans
        (add_le_add_left (norm_add_le r (3*p*q)) ‖p^3‖)
      change ‖r‖≤B at h3
      change ‖r+3*p*q+p^3‖≤_
      linarith only [hn,h3,hq,ha',h13,h23]
  rw [hEq]
  convert h using 1
  unfold B
  ring

#print axioms R41_iterated_cexp_jets
#print axioms R41_outerPhase_bound
end StrongMaximalEndpoint
