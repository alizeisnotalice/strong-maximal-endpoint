import StrongMaximal.ChangedActionPoissonBinomialLaw

open MeasureTheory
open scoped BigOperators ENNReal
namespace StrongMaximalEndpoint

noncomputable def R36_iid (a : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => incrementLaw a)

def R36_total {n : ℕ} (z : Fin n → ℝ) : ℝ := ∑ i, z i

theorem R36_iid_relabel (a : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℝ => fun i => z (e i)) (R36_iid a n) (R36_iid a n) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have he : (E : (Fin n → ℝ) → (Fin n → ℝ)) = fun z i => z (e i) := by
    funext z i
    simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← he]
  exact measurePreserving_piCongrLeft (fun _ => incrementLaw a) e.symm

theorem R36_total_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    R36_total (fun i => z (e i)) = R36_total z := by
  unfold R36_total
  exact Equiv.sum_comp e z

/-- Relabel an arbitrary terminal-weighted observable for the actual iid
reference action law. Neither a conditional distribution nor Gaussian
approximation appears. -/
theorem R36_weighted_relabel (a : ℝ) {n : ℕ}
    (e : Equiv.Perm (Fin n)) (F : ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) :
    (∫ z, F (R36_total z)*G (fun i => z (e i)) ∂R36_iid a n) =
      ∫ z, F (R36_total z)*G z ∂R36_iid a n := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  let H := fun z : Fin n → ℝ => F (R36_total z)*G z
  have hE : (E : (Fin n → ℝ) → (Fin n → ℝ)) = fun z i => z (e i) := by
    funext z i
    simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hp : MeasurePreserving E (R36_iid a n) (R36_iid a n) := by
    rw [hE]; exact R36_iid_relabel a e
  have he := hp.integral_comp' H
  rw [hE] at he
  change (∫ z, F (R36_total (fun i => z (e i)))*G (fun i => z (e i)) ∂R36_iid a n) = _ at he
  simp_rw [R36_total_relabel e] at he
  exact he

theorem R36_weighted_single_exchange (a : ℝ) {n : ℕ} (F g : ℝ → ℝ) (i j : Fin n) :
    (∫ z, F (R36_total z)*g (z i) ∂R36_iid a n) =
      ∫ z, F (R36_total z)*g (z j) ∂R36_iid a n := by
  have h := R36_weighted_relabel a (Equiv.swap j i) F (fun z => g (z j))
  simpa only [Equiv.swap_apply_left] using h

theorem R36_exists_pair_relabel {n : ℕ} {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) :
    ∃ e : Equiv.Perm (Fin n), e u = i ∧ e v = j := by
  let e := Equiv.swap u i
  have hu : e u = i := Equiv.swap_apply_left _ _
  have hv : e v ≠ i := by
    intro h
    exact huv (e.injective (hu.trans h.symm))
  let d := Equiv.swap (e v) j
  refine ⟨e.trans d, ?_, ?_⟩
  · change d (e u) = i
    rw [hu]
    exact Equiv.swap_apply_of_ne_of_ne hv.symm hij
  · change d (e v) = j
    exact Equiv.swap_apply_left _ _

theorem R36_weighted_pair_exchange (a : ℝ) {n : ℕ} (F : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) :
    (∫ z, F (R36_total z)*g (z i) (z j) ∂R36_iid a n) =
      ∫ z, F (R36_total z)*g (z u) (z v) ∂R36_iid a n := by
  obtain ⟨e, he, he'⟩ := R36_exists_pair_relabel hij huv
  have h := R36_weighted_relabel a e F (fun z => g (z u) (z v))
  simpa only [he,he'] using h

#print axioms R36_weighted_single_exchange
#print axioms R36_weighted_pair_exchange
end StrongMaximalEndpoint
