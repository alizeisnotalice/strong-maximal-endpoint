import StrongMaximal.Basic

namespace StrongMaximalEndpoint

open MeasureTheory
open scoped ENNReal

/-- The actual rectangle from the lower side of the paper's bridge: one
endpoint in each coordinate is the receiver, the other is its signed
reflection scaled by the prescribed fixed action. -/
def receiverRect {n : ℕ} (x r : Fin n → ℝ) (hx : ∀ i, x i ≠ 0)
    (hr : ∀ i, 0 ≤ r i) : Rect n where
  lo i := min (x i) (-(r i * x i))
  hi i := max (x i) (-(r i * x i))
  lt i := by
    apply min_lt_max.mpr
    intro heq
    have hz : (1 + r i) * x i = 0 := by linarith [heq]
    exact (mul_ne_zero (by linarith [hr i]) (hx i)) hz

theorem receiver_mem_receiverRect {n : ℕ} (x r : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    x ∈ (receiverRect x r hx hr).carrier := by
  exact ⟨fun _ => min_le_left _ _, fun _ => le_max_left _ _⟩

theorem receiverRect_subset_unitCube {n : ℕ} (x r : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i)
    (hx1 : ∀ i, |x i| ≤ 1) (hr1 : ∀ i, r i ≤ 1) :
    (receiverRect x r hx hr).carrier ⊆
      Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1) := by
  intro y hy
  have has (i : Fin n) : |-(r i * x i)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (hr i)]
    exact (mul_le_mul_of_nonneg_left (hx1 i) (hr i)).trans (by simpa using hr1 i)
  constructor
  · intro i
    apply le_trans _ (hy.1 i)
    exact le_min (abs_le.mp (hx1 i)).1 (abs_le.mp (has i)).1
  · intro i
    apply (hy.2 i).trans
    exact max_le (abs_le.mp (hx1 i)).2 (abs_le.mp (has i)).2

theorem receiverRect_volume {n : ℕ} (x r : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    (receiverRect x r hx hr).volume = ∏ i, (1 + r i) * |x i| := by
  unfold Rect.volume
  refine Finset.prod_congr rfl fun i _ => ?_
  change max (x i) (-(r i * x i)) - min (x i) (-(r i * x i)) = _
  by_cases hp : 0 ≤ x i
  · have hle : -(r i * x i) ≤ x i := by linarith [mul_nonneg (hr i) hp]
    rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg hp]
    ring
  · have hle : x i ≤ -(r i * x i) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (hr i) (le_of_not_ge hp)]
    rw [max_eq_right hle, min_eq_left hle, abs_of_neg (lt_of_not_ge hp)]
    ring

/-- The witness uses this single actual rectangle, not a composition of
coordinate suprema. -/
theorem receiverRect_average_le_strongMax {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (x r : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    (∫⁻ y in (receiverRect x r hx hr).carrier, ENNReal.ofReal |f y|) /
      ENNReal.ofReal (∏ i, (1 + r i) * |x i|) ≤ strongMax n f x := by
  rw [← receiverRect_volume x r hx hr]
  unfold strongMax
  exact le_iSup (fun S : RectsAt n x =>
    (∫⁻ y in Set.Icc S.1.lo S.1.hi, ENNReal.ofReal |f y|) / ENNReal.ofReal S.1.volume)
    ⟨receiverRect x r hx hr, receiver_mem_receiverRect x r hx hr⟩

/-- The coordinate planes excluded by the receiver rectangle have
Lebesgue measure zero. -/
theorem ae_receiver_nonzero {n : ℕ} :
    ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i, x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  rw [volume_pi]
  exact Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0

/-- Restricting Lebesgue measure to the actual witness box gives the
product of the restricted one-dimensional measures. -/
theorem restrict_volume_rect {n : ℕ} (R : Rect n) :
    (volume : Measure (Fin n → ℝ)).restrict R.carrier =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (Set.Icc (R.lo i) (R.hi i))) := by
  rw [Rect.carrier, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]

#print axioms restrict_volume_rect
#print axioms ae_receiver_nonzero
#print axioms receiverRect_average_le_strongMax
#print axioms receiverRect
#print axioms receiver_mem_receiverRect
#print axioms receiverRect_subset_unitCube
#print axioms receiverRect_volume

end StrongMaximalEndpoint
