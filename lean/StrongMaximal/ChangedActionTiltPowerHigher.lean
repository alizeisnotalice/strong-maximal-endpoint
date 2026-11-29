import StrongMaximal.ChangedActionTiltPowerJet

namespace StrongMaximalEndpoint
open Filter Set
open scoped Topology ContDiff

noncomputable def R41_powD1 (n : ℕ) (z h : ℂ) : ℂ :=
  ((n:ℂ)+3)*z^(n+2)*h

noncomputable def R41_powD2 (n : ℕ) (z h k : ℂ) : ℂ :=
  ((n:ℂ)+3)*((n:ℂ)+2)*z^(n+1)*h^2 +
    ((n:ℂ)+3)*z^(n+2)*k

noncomputable def R41_powD3 (n : ℕ) (z h k l : ℂ) : ℂ :=
  ((n:ℂ)+3)*((n:ℂ)+2)*((n:ℂ)+1)*z^n*h^3 +
    3*((n:ℂ)+3)*((n:ℂ)+2)*z^(n+1)*h*k +
    ((n:ℂ)+3)*z^(n+2)*l

theorem R41_hasDerivAt_power_first {P : ℝ→ℂ} {x : ℝ} {p : ℂ}
    (hp : HasDerivAt P p x) (n : ℕ) :
    HasDerivAt (fun t => P t^(n+3)) (R41_powD1 n (P x) p) x := by
  convert hp.pow (n+3) using 1
  unfold R41_powD1
  rw [show n+3-1=n+2 by omega]
  push_cast
  ring

theorem R41_hasDerivAt_power_second {P P₁ : ℝ→ℂ} {x : ℝ} {p₂ : ℂ}
    (hp : HasDerivAt P (P₁ x) x) (hp₁ : HasDerivAt P₁ p₂ x) (n : ℕ) :
    HasDerivAt (fun t => R41_powD1 n (P t) (P₁ t))
      (R41_powD2 n (P x) (P₁ x) p₂) x := by
  have h := ((hp.pow (n+2)).mul hp₁).const_mul ((n:ℂ)+3)
  convert h using 1
  · funext t
    unfold R41_powD1
    simp only [Pi.pow_apply,Pi.mul_apply]
    ring
  · unfold R41_powD2
    rw [show n+2-1=n+1 by omega]
    simp only [Pi.pow_apply]
    push_cast
    ring

theorem R41_hasDerivAt_power_third {P P₁ P₂ : ℝ→ℂ} {x : ℝ} {p₃ : ℂ}
    (hp : HasDerivAt P (P₁ x) x) (hp₁ : HasDerivAt P₁ (P₂ x) x)
    (hp₂ : HasDerivAt P₂ p₃ x) (n : ℕ) :
    HasDerivAt (fun t => R41_powD2 n (P t) (P₁ t) (P₂ t))
      (R41_powD3 n (P x) (P₁ x) (P₂ x) p₃) x := by
  have h1 := ((hp.pow (n+1)).mul (hp₁.pow 2)).const_mul (((n:ℂ)+3)*((n:ℂ)+2))
  have h2 := ((hp.pow (n+2)).mul hp₂).const_mul ((n:ℂ)+3)
  convert h1.add h2 using 1
  · funext t
    unfold R41_powD2
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    ring
  · unfold R41_powD3
    rw [show n+1-1=n by omega,show n+2-1=n+1 by omega]
    simp only [Pi.pow_apply,Nat.reduceSub,pow_one]
    push_cast
    ring

theorem R41_iteratedDeriv_power_jets {P : ℝ→ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hP : ContDiffOn ℝ ⊤ P I) {x : ℝ} (hx : x∈I) (n : ℕ) :
    deriv (fun t => P t^(n+3)) x=R41_powD1 n (P x) (deriv P x) ∧
    iteratedDeriv 2 (fun t => P t^(n+3)) x=
      R41_powD2 n (P x) (deriv P x) (iteratedDeriv 2 P x) ∧
    iteratedDeriv 3 (fun t => P t^(n+3)) x=
      R41_powD3 n (P x) (deriv P x) (iteratedDeriv 2 P x) (iteratedDeriv 3 P x) := by
  let f := fun t => P t^(n+3)
  let P₁ := deriv P
  let P₂ := iteratedDeriv 2 P
  let P₃ := iteratedDeriv 3 P
  let f₁ := fun t => R41_powD1 n (P t) (P₁ t)
  let f₂ := fun t => R41_powD2 n (P t) (P₁ t) (P₂ t)
  have hP₁ : ContDiffOn ℝ ⊤ P₁ I := hP.deriv_of_isOpen hI le_top
  have hP₂ : ContDiffOn ℝ ⊤ P₂ I := by
    unfold P₂
    change ContDiffOn ℝ ⊤ (iteratedDeriv (1+1) P) I
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact hP₁.deriv_of_isOpen hI le_top
  have hp (t : ℝ) (ht : t∈I) : HasDerivAt P (P₁ t) t :=
    (((hP t ht).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hp₁ (t : ℝ) (ht : t∈I) : HasDerivAt P₁ (P₂ t) t := by
    unfold P₂
    change HasDerivAt P₁ (iteratedDeriv (1+1) P t) t
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (((hP₁ t ht).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hp₂ (t : ℝ) (ht : t∈I) : HasDerivAt P₂ (P₃ t) t := by
    unfold P₃
    change HasDerivAt P₂ (iteratedDeriv (2+1) P t) t
    rw [iteratedDeriv_succ]
    exact (((hP₂ t ht).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have e1 (t : ℝ) (ht : t∈I) : deriv f t=f₁ t :=
    (R41_hasDerivAt_power_first (hp t ht) n).deriv
  have e2 (t : ℝ) (ht : t∈I) : iteratedDeriv 2 f t=f₂ t := by
    have h : ∀ᶠ u in 𝓝 t, u∈I := hI.mem_nhds ht
    have e : deriv f =ᶠ[𝓝 t] f₁ := h.mono (fun u hu=>e1 u hu)
    change iteratedDeriv (1+1) f t = _
    rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv_eq]
    exact (R41_hasDerivAt_power_second (hp t ht) (hp₁ t ht) n).deriv
  refine ⟨e1 x hx,e2 x hx,?_⟩
  have h : ∀ᶠ t in 𝓝 x, t∈I := hI.mem_nhds hx
  have e : iteratedDeriv 2 f =ᶠ[𝓝 x] f₂ := h.mono (fun t ht=>e2 t ht)
  change iteratedDeriv (2+1) f x = _
  rw [iteratedDeriv_succ,e.deriv_eq]
  exact (R41_hasDerivAt_power_third (hp x hx) (hp₁ x hx) (hp₂ x hx) n).deriv

/-- Preserve the n−1 undifferentiated damping factors in an error
monomial with an additional jet-product multiplier. -/
theorem R41_power_mul_difference_bound {p q X Y : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hX : ‖X‖≤U) (hXY : ‖X-Y‖≤V) (k : ℕ) :
    ‖p^k*X-q^k*Y‖≤(k:ℝ)*ρ^(k-1)*δ*U+ρ^k*V := by
  rw [show p^k*X-q^k*Y = (p^k-q^k)*X+q^k*(X-Y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow]
  exact add_le_add
    (mul_le_mul (R41_tilt_power_difference_le hρ hp hq he k) hX (norm_nonneg _)
      (by positivity [le_trans (norm_nonneg _) he]))
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _) hXY (norm_nonneg _) (by positivity))

theorem R41_jet_product_error {x y z w : ℂ} {U V : ℝ}
    (hx : ‖x‖≤U) (hw : ‖w‖≤U) (hxy : ‖x-y‖≤V) (hzw : ‖z-w‖≤V) :
    ‖x*z-y*w‖≤2*U*V := by
  rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul hx hzw (norm_nonneg _) (le_trans (norm_nonneg _) hx)
  have h2 := mul_le_mul hxy hw (norm_nonneg _) (le_trans (norm_nonneg _) hxy)
  nlinarith only [h1,h2]

noncomputable def R41_jet_error (ρ δ U V : ℝ) (m k : ℕ) : ℝ :=
  (k:ℝ)*ρ^(k-1)*δ*U^m+ρ^k*(m:ℝ)*U^(m-1)*V

theorem R41_jet_error_one {p q x y : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hx : ‖x‖≤U) (hxy : ‖x-y‖≤V) (k : ℕ) :
    ‖p^k*x-q^k*y‖≤R41_jet_error ρ δ U V 1 k := by
  simpa [R41_jet_error] using R41_power_mul_difference_bound hρ hp hq he hx hxy k

theorem R41_jet_error_two {p q x y z w : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hx : ‖x‖≤U) (hz : ‖z‖≤U) (hw : ‖w‖≤U)
    (hxy : ‖x-y‖≤V) (hzw : ‖z-w‖≤V) (k : ℕ) :
    ‖p^k*(x*z)-q^k*(y*w)‖≤R41_jet_error ρ δ U V 2 k := by
  have hxz : ‖x*z‖≤U^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul hx hz (norm_nonneg _) (le_trans (norm_nonneg _) hx)
  have h := R41_power_mul_difference_bound hρ hp hq he hxz
    (R41_jet_product_error hx hw hxy hzw) k
  unfold R41_jet_error
  push_cast
  simp only [pow_one]
  convert h using 1
  ring

theorem R41_jet_error_two_pow {p q x y : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hx : ‖x‖≤U) (hy : ‖y‖≤U) (hxy : ‖x-y‖≤V) (k : ℕ) :
    ‖p^k*x^2-q^k*y^2‖≤R41_jet_error ρ δ U V 2 k := by
  simpa only [pow_two] using R41_jet_error_two hρ hp hq he hx hx hy hxy hxy k

theorem R41_jet_error_three_pow {p q x y : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hx : ‖x‖≤U) (hy : ‖y‖≤U) (hxy : ‖x-y‖≤V) (k : ℕ) :
    ‖p^k*x^3-q^k*y^3‖≤R41_jet_error ρ δ U V 3 k := by
  have hX : ‖x^3‖≤U^3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
  have hU : 0≤U := le_trans (norm_nonneg _) hx
  have hV : ‖x^3-y^3‖≤3*U^2*V := by
    simpa using R41_tilt_power_difference_le hU hx hy hxy 3
  have h := R41_power_mul_difference_bound hρ hp hq he hX hV k
  unfold R41_jet_error
  rw [show (3:ℕ)-1=2 by decide]
  push_cast
  convert h using 1
  ring

theorem R41_norm_complex_nat_add (n k : ℕ) :
    ‖(n:ℂ)+(k:ℂ)‖=(n:ℝ)+(k:ℝ) := by
  rw [← Nat.cast_add,Complex.norm_natCast,Nat.cast_add]

theorem R41_powD2_difference_bound {p q p₁ q₁ p₂ q₂ : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hp₁ : ‖p₁‖≤U) (hq₁ : ‖q₁‖≤U) (h₁ : ‖p₁-q₁‖≤V)
    (hp₂ : ‖p₂‖≤U) (h₂ : ‖p₂-q₂‖≤V) (n : ℕ) :
    ‖R41_powD2 n p p₁ p₂-R41_powD2 n q q₁ q₂‖ ≤
      ((n:ℝ)+3)*((n:ℝ)+2)*R41_jet_error ρ δ U V 2 (n+1) +
      ((n:ℝ)+3)*R41_jet_error ρ δ U V 1 (n+2) := by
  let A := p^(n+1)*p₁^2-q^(n+1)*q₁^2
  let B := p^(n+2)*p₂-q^(n+2)*q₂
  have heq : R41_powD2 n p p₁ p₂-R41_powD2 n q q₁ q₂ =
      ((n:ℂ)+3)*((n:ℂ)+2)*A+((n:ℂ)+3)*B := by unfold R41_powD2 A B; ring
  rw [heq]
  apply (norm_add_le _ _).trans
  have h3 : ‖(n:ℂ)+3‖=(n:ℝ)+3 := by
    simpa only [Nat.cast_ofNat] using R41_norm_complex_nat_add n 3
  have h2' : ‖(n:ℂ)+2‖=(n:ℝ)+2 := by
    simpa only [Nat.cast_ofNat] using R41_norm_complex_nat_add n 2
  simp only [norm_mul,h3,h2']
  exact add_le_add (mul_le_mul_of_nonneg_left
    (R41_jet_error_two_pow hρ hp hq he hp₁ hq₁ h₁ _) (by positivity))
    (mul_le_mul_of_nonneg_left (R41_jet_error_one hρ hp hq he hp₂ h₂ _) (by positivity))

theorem R41_powD3_difference_bound {p q p₁ q₁ p₂ q₂ p₃ q₃ : ℂ} {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ) (he : ‖p-q‖≤δ)
    (hp₁ : ‖p₁‖≤U) (hq₁ : ‖q₁‖≤U) (h₁ : ‖p₁-q₁‖≤V)
    (hp₂ : ‖p₂‖≤U) (hq₂ : ‖q₂‖≤U) (h₂ : ‖p₂-q₂‖≤V)
    (hp₃ : ‖p₃‖≤U) (h₃ : ‖p₃-q₃‖≤V) (n : ℕ) :
    ‖R41_powD3 n p p₁ p₂ p₃-R41_powD3 n q q₁ q₂ q₃‖ ≤
      ((n:ℝ)+3)*((n:ℝ)+2)*((n:ℝ)+1)*R41_jet_error ρ δ U V 3 n +
      3*((n:ℝ)+3)*((n:ℝ)+2)*R41_jet_error ρ δ U V 2 (n+1) +
      ((n:ℝ)+3)*R41_jet_error ρ δ U V 1 (n+2) := by
  let A := p^n*p₁^3-q^n*q₁^3
  let B := p^(n+1)*(p₁*p₂)-q^(n+1)*(q₁*q₂)
  let C := p^(n+2)*p₃-q^(n+2)*q₃
  have heq : R41_powD3 n p p₁ p₂ p₃-R41_powD3 n q q₁ q₂ q₃ =
      ((n:ℂ)+3)*((n:ℂ)+2)*((n:ℂ)+1)*A +
      3*((n:ℂ)+3)*((n:ℂ)+2)*B+((n:ℂ)+3)*C := by unfold R41_powD3 A B C; ring
  rw [heq]
  let A' := ((n:ℂ)+3)*((n:ℂ)+2)*((n:ℂ)+1)*A
  let B' := 3*((n:ℂ)+3)*((n:ℂ)+2)*B
  let C' := ((n:ℂ)+3)*C
  have hh := (norm_add_le (A'+B') C').trans (add_le_add_left (norm_add_le A' B') ‖C'‖)
  apply hh.trans
  have h3' : ‖(n:ℂ)+3‖=(n:ℝ)+3 := by
    simpa only [Nat.cast_ofNat] using R41_norm_complex_nat_add n 3
  have h2' : ‖(n:ℂ)+2‖=(n:ℝ)+2 := by
    simpa only [Nat.cast_ofNat] using R41_norm_complex_nat_add n 2
  have h1' : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by
    simpa only [Nat.cast_one] using R41_norm_complex_nat_add n 1
  dsimp only [A',B',C']
  simp only [norm_mul,h3',h2',h1']
  norm_num
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (R41_jet_error_three_pow hρ hp hq he hp₁ hq₁ h₁ _) (by positivity))
    (mul_le_mul_of_nonneg_left (R41_jet_error_two hρ hp hq he hp₁ hp₂ hq₂ h₁ h₂ _) (by positivity)))
    (mul_le_mul_of_nonneg_left (R41_jet_error_one hρ hp hq he hp₃ h₃ _) (by positivity))

#print axioms R41_powD2_difference_bound
#print axioms R41_powD3_difference_bound
#print axioms R41_iteratedDeriv_power_jets
#print axioms R41_power_mul_difference_bound
#print axioms R41_jet_error_two_pow
#print axioms R41_jet_error_three_pow
end StrongMaximalEndpoint
