import StrongMaximal.ChangedActionPoissonBridgeMoments

open MeasureTheory
open scoped BigOperators ENNReal
namespace StrongMaximalEndpoint

theorem R36_weighted_centered_quad_expand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F X : Ω → ℝ) (c ℓ : ℝ) (h0 : Integrable F μ)
    (h1 : Integrable (fun z => F z*X z) μ)
    (h2 : Integrable (fun z => F z*X z^2) μ) :
    (∫ z, F z*(X z/c-ℓ)^2 ∂μ) =
      (1/c^2)*(∫ z, F z*X z^2 ∂μ) -
      (2*ℓ/c)*(∫ z, F z*X z ∂μ) + ℓ^2*(∫ z, F z ∂μ) := by
  have he (z : Ω) : F z*(X z/c-ℓ)^2 =
      ((1/c^2)*(F z*X z^2) - (2*ℓ/c)*(F z*X z)) + ℓ^2*F z := by ring
  simp_rw [he]
  have ha : Integrable (fun z => (1/c^2)*(F z*X z^2)) μ := h2.const_mul _
  have hb : Integrable (fun z => (2*ℓ/c)*(F z*X z)) μ := h1.const_mul _
  have hc : Integrable (fun z => ℓ^2*F z) μ := h0.const_mul _
  have hd : Integrable (fun z => (1/c^2)*(F z*X z^2) - (2*ℓ/c)*(F z*X z)) μ := ha.sub hb
  rw [integral_add hd hc, integral_sub ha hb, integral_const_mul, integral_const_mul,
    integral_const_mul]

theorem R36_weighted_partial_centered (a : ℝ) {n : ℕ}
    (F : ℝ → ℝ) (ℓ : ℝ) (s : Finset (Fin n)) (hs : s.Nonempty)
    {i j : Fin n} (hij : i ≠ j)
    (h0 : Integrable (fun z => F (R36_total z)) (R36_iid a n))
    (h1 : ∀ u, Integrable (fun z => F (R36_total z)*z u) (R36_iid a n))
    (h2 : ∀ u v, Integrable (fun z => F (R36_total z)*(z u*z v)) (R36_iid a n)) :
    let A := ∫ z, F (R36_total z)*(z i*z i) ∂R36_iid a n
    let B := ∫ z, F (R36_total z)*(z i*z j) ∂R36_iid a n
    (∫ z, F (R36_total z)*((∑ u ∈ s, z u)/(s.card:ℝ)-ℓ)^2 ∂R36_iid a n) =
      (∫ z, F (R36_total z)*(R36_total z/(n:ℝ)-ℓ)^2 ∂R36_iid a n) +
        (1/(s.card:ℝ)-1/(n:ℝ))*(A-B) := by
  let M := R36_iid a n
  let f := fun z : Fin n → ℝ => F (R36_total z)
  let X := fun (s : Finset (Fin n)) (z : Fin n → ℝ) => ∑ u ∈ s, z u
  have hX1 (s : Finset (Fin n)) : Integrable (fun z => f z*X s z) M := by
    have he (z : Fin n → ℝ) : f z*X s z = ∑ u ∈ s, f z*z u := by unfold X; rw [Finset.mul_sum]
    simp_rw [he]
    exact integrable_finsetSum _ (fun u _ => h1 u)
  have hX2 (s : Finset (Fin n)) : Integrable (fun z => f z*(X s z)^2) M := by
    have he (z : Fin n → ℝ) : f z*(X s z)^2 = ∑ u ∈ s, ∑ v ∈ s, f z*(z v*z u) := by
      unfold X
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    simp_rw [he]
    exact integrable_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => h2 v u))
  have ht : (0:ℕ) < n := Nat.pos_of_ne_zero (by intro hn; subst n; exact Fin.elim0 i)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsR : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have hF (s : Finset (Fin n)) := R36_weighted_centered_quad_expand M f (X s)
    (s.card:ℝ) ℓ h0 (hX1 s) (hX2 s)
  have hL (s : Finset (Fin n)) := R36_weighted_partial_linear a F s i h1
  have hQ (s : Finset (Fin n)) := R36_weighted_partial_square a F s hij h2
  dsimp only at hQ
  have h (s : Finset (Fin n)) :
      (∫ z, f z*(X s z/(s.card:ℝ)-ℓ)^2 ∂M) =
      (1/(s.card:ℝ)^2)*
        ((s.card:ℝ)*(∫ z, f z*(z i*z i) ∂M) +
          (s.card:ℝ)*((s.card:ℝ)-1)*(∫ z, f z*(z i*z j) ∂M)) -
      (2*ℓ/(s.card:ℝ))*((s.card:ℝ)*(∫ z, f z*z i ∂M)) + ℓ^2*(∫ z, f z ∂M) := by
    rw [hF s]
    change (1/(s.card:ℝ)^2)*(∫ z, F (R36_total z)*(∑ u ∈ s, z u)^2 ∂R36_iid a n) -
      (2*ℓ/(s.card:ℝ))*(∫ z, F (R36_total z)*(∑ u ∈ s, z u) ∂R36_iid a n)
      + _ = _
    rw [hL s,hQ s]
  change (∫ z, f z*(X s z/(s.card:ℝ)-ℓ)^2 ∂M) =
    (∫ z, f z*(X Finset.univ z/(n:ℝ)-ℓ)^2 ∂M) + _
  have hu := h (Finset.univ : Finset (Fin n))
  simp only [Finset.card_univ,Fintype.card_fin] at hu
  rw [h s, hu]
  field_simp [hnR,hsR]
  <;> ring

/-- Interpret A-B as the true nonnegative terminal-weighted pair-difference
moment, suitable for a direct two-coordinate Gamma/Bernoulli calculation. -/
theorem R36_weighted_pair_difference (a : ℝ) {n : ℕ}
    (F : ℝ → ℝ) (i j : Fin n)
    (h2 : ∀ u v, Integrable (fun z => F (R36_total z)*(z u*z v)) (R36_iid a n)) :
    (∫ z, F (R36_total z)*((z i-z j)^2/2) ∂R36_iid a n) =
      (∫ z, F (R36_total z)*(z i*z i) ∂R36_iid a n) -
        (∫ z, F (R36_total z)*(z i*z j) ∂R36_iid a n) := by
  let M := R36_iid a n
  let H := fun (u v : Fin n) (z : Fin n → ℝ) => F (R36_total z)*(z u*z v)
  have he (z : Fin n → ℝ) :
      F (R36_total z)*((z i-z j)^2/2) =
        (1/2:ℝ)*(H i i z+H j j z)-H i j z := by unfold H; ring
  have hD : (∫ z, H j j z ∂M) = ∫ z, H i i z ∂M :=
    R36_weighted_single_exchange a F (fun u => u*u) j i
  have hA : Integrable (fun z => H i i z+H j j z) M := (h2 i i).add (h2 j j)
  have hB : Integrable (fun z => (1/2:ℝ)*(H i i z+H j j z)) M := hA.const_mul _
  simp_rw [he]
  rw [integral_sub hB (h2 i j), integral_const_mul, integral_add (h2 i i) (h2 j j), hD]
  change (1/2:ℝ)*(_+_)-_ = _
  ring

#print axioms R36_weighted_pair_difference
#print axioms R36_weighted_partial_centered
end StrongMaximalEndpoint
