import StrongMaximal.UpperBox
import StrongMaximal.EndpointTruncation

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- Full literal strong maximal endpoint upper comparison, for all measurable
admissible inputs, with the effective subfamily of accumulated-log feedback. -/
theorem endpointConst_le_logMarkovR (n : ℕ) (hn : 0 < n) :
    endpointConst n ≤ logMarkovR n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply endpointConst_le_of_bounded_box
  intro f hm hp hb hbox
  obtain ⟨B,hB⟩ := hb
  obtain ⟨j,hj⟩ := hbox
  let L : ℝ := (j:ℝ)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hsp (i : Fin (k+1)) (y : Fin (k+1) → ℝ) (hi : |y i| > L) : f y = 0 := by
    apply hj
    intro hh
    exact (not_lt_of_ge ((show |y i| ≤ (j:ℝ) from hh i).trans (by dsimp [L]; linarith))) hi
  exact boxed_strong_halo_le_logMarkov_budget hm hp (le_max_right B 0)
    (fun y => (hB y).trans (le_max_left _ _)) hL hsp

theorem rankQ_endpoint_logMarkov_bridge (n : ℕ) (hn : 0 < n) :
    rankQ n ≤ endpointConst n ∧ endpointConst n ≤ logMarkovR n :=
  ⟨rankQ_le_endpoint n hn, endpointConst_le_logMarkovR n hn⟩

#print axioms endpointConst_le_logMarkovR
#print axioms rankQ_endpoint_logMarkov_bridge
end StrongMaximalEndpoint

