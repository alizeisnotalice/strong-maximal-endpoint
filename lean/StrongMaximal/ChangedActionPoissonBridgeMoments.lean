import StrongMaximal.ChangedActionPoissonExchangeable

open MeasureTheory
open scoped BigOperators ENNReal
namespace StrongMaximalEndpoint

theorem R36_weighted_partial_linear (a : ℝ) {n : ℕ}
    (F : ℝ → ℝ) (s : Finset (Fin n)) (i : Fin n)
    (hI : ∀ j, Integrable (fun z => F (R36_total z)*z j) (R36_iid a n)) :
    (∫ z, F (R36_total z)*(∑ j ∈ s, z j) ∂R36_iid a n) =
      (s.card:ℝ)*(∫ z, F (R36_total z)*z i ∂R36_iid a n) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hI j)]
  calc
    _ = ∑ _j ∈ s, ∫ z, F (R36_total z)*z i ∂R36_iid a n :=
      Finset.sum_congr rfl (fun j _ => R36_weighted_single_exchange a F id j i)
    _ = _ := by simp

theorem R36_weighted_partial_square (a : ℝ) {n : ℕ}
    (F : ℝ → ℝ) (s : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hI : ∀ u v, Integrable (fun z => F (R36_total z)*(z u*z v)) (R36_iid a n)) :
    let m := s.card
    let A := ∫ z, F (R36_total z)*(z i*z i) ∂R36_iid a n
    let B := ∫ z, F (R36_total z)*(z i*z j) ∂R36_iid a n
    (∫ z, F (R36_total z)*(∑ u ∈ s, z u)^2 ∂R36_iid a n) =
      (m:ℝ)*A + (m:ℝ)*((m:ℝ)-1)*B := by
  classical
  let A := ∫ z, F (R36_total z)*(z i*z i) ∂R36_iid a n
  let B := ∫ z, F (R36_total z)*(z i*z j) ∂R36_iid a n
  let G := fun (u v : Fin n) (z : Fin n → ℝ) => F (R36_total z)*(z u*z v)
  have he (z : Fin n → ℝ) : F (R36_total z)*(∑ u ∈ s, z u)^2 =
      ∑ u ∈ s, ∑ v ∈ s, G u v z := by
    unfold G
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [mul_comm (z v) (z u)]
  simp_rw [he]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hI u v))]
  simp_rw [integral_finsetSum _ (fun v _ => hI _ v)]
  have hi (u : Fin n) (hu : u ∈ s) :
      (∑ v ∈ s, ∫ z, G u v z ∂R36_iid a n) =
        A+((s.card-1:ℕ):ℝ)*B := by
    let g := fun v => ∫ z, G u v z ∂R36_iid a n
    have hD : g u = A := R36_weighted_single_exchange a F (fun x => x*x) u i
    have hO (v : Fin n) (hv : v ∈ s.erase u) : g v = B :=
      R36_weighted_pair_exchange a F (fun x y => x*y)
        (Finset.ne_of_mem_erase hv).symm hij
    change ∑ v ∈ s, g v = _
    rw [← Finset.sum_erase_add s g hu, hD, Finset.sum_congr rfl hO,
      Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul, add_comm]
  by_cases hs : s.Nonempty
  · rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_pos.mpr hs)]
    change (s.card:ℝ)*(A+((s.card:ℝ)-1)*B) = _
    ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

theorem R36_iid_all_nonnegative {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∀ᵐ z ∂R36_iid a n, ∀ i, 0 ≤ z i := by
  unfold R36_iid
  exact Filter.eventually_all.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (i:=i)).eventually (R41_increment_nonneg_ae ha)

/-- Integrability with real terminal weights on a bounded positive range.
The partial sum moments below do not require unproved expectations. -/
theorem R36_weighted_coordinate_integrable {a : ℝ} {n : ℕ} (ha : 0 ≤ a)
    {F : ℝ → ℝ} (hF : Measurable F) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ x, |F x| ≤ L) (hS : ∀ x > R, F x = 0) (i j : Fin n) :
    Integrable (fun z => F (R36_total z)*z i) (R36_iid a n) ∧
    Integrable (fun z => F (R36_total z)*(z i*z j)) (R36_iid a n) := by
  letI : IsProbabilityMeasure (R36_iid a n) := by unfold R36_iid; infer_instance
  have hm : Measurable (fun z : Fin n → ℝ => F (R36_total z)) :=
    hF.comp (by unfold R36_total; fun_prop)
  have h1 : Measurable (fun z : Fin n → ℝ => F (R36_total z)*z i) :=
    hm.mul (measurable_pi_apply i)
  have h2 : Measurable (fun z : Fin n → ℝ => F (R36_total z)*(z i*z j)) :=
    hm.mul ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hb : ∀ᵐ z ∂R36_iid a n, ‖F (R36_total z)*z i‖ ≤ L*R ∧
      ‖F (R36_total z)*(z i*z j)‖ ≤ L*R^2 := by
    filter_upwards [R36_iid_all_nonnegative ha n] with z hz
    by_cases h : R36_total z ≤ R
    · have hi : z i ≤ R := (Finset.single_le_sum (f:=z) (fun k _ => hz k)
        (Finset.mem_univ i)).trans h
      have hj : z j ≤ R := (Finset.single_le_sum (f:=z) (fun k _ => hz k)
        (Finset.mem_univ j)).trans h
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hz i), abs_of_nonneg (hz j)]
      exact ⟨mul_le_mul (hB _) hi (hz i) hL,
        mul_le_mul (hB _) ((mul_le_mul hi hj (hz j) hR).trans_eq (by ring))
          (mul_nonneg (hz i) (hz j)) hL⟩
    · simp [hS _ (lt_of_not_ge h), mul_nonneg hL hR, mul_nonneg hL (sq_nonneg R)]
  exact ⟨Integrable.of_bound h1.aestronglyMeasurable _ (hb.mono fun _ h => h.1),
    Integrable.of_bound h2.aestronglyMeasurable _ (hb.mono fun _ h => h.2)⟩

#print axioms R36_weighted_partial_linear
#print axioms R36_weighted_partial_square
#print axioms R36_weighted_coordinate_integrable
end StrongMaximalEndpoint
