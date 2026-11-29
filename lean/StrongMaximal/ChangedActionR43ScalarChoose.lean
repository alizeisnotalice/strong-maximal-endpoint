import StrongMaximal.ChangedActionR43CurrentActive

namespace StrongMaximalEndpoint

/-- Choose one positive common tolerance for finitely many positive
target budgets, without making the eventual time depend on the state. -/
theorem R43_choose_scalar_tolerance (L B : List ℝ) (hB : ∀ ε∈B, 0<ε) :
    ∃ u : ℝ, 0<u ∧ u ≤ 1 ∧ ∀ C∈L, ∀ ε∈B, C*u ≤ ε := by
  let maxL (J : List ℝ) := J.foldr max 1
  let minB (J : List ℝ) := J.foldr min 1
  have hMax (J : List ℝ) : 1 ≤ maxL J ∧ ∀ x∈J, x ≤ maxL J := by
    induction J with
    | nil => simp [maxL]
    | cons y J ih =>
      change 1 ≤ max y (maxL J) ∧ ∀ x∈y::J, x ≤ max y (maxL J)
      refine ⟨ih.1.trans (le_max_right _ _),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h|h
      · subst x; exact le_max_left _ _
      · exact (ih.2 x h).trans (le_max_right _ _)
  have hMin (J : List ℝ) (hJ : ∀ x∈J, 0<x) :
      0 < minB J ∧ minB J ≤ 1 ∧ ∀ x∈J,minB J ≤ x := by
    induction J with
    | nil => simp [minB]
    | cons y J ih =>
      have h := ih (fun x hx => hJ x (List.mem_cons.mpr (Or.inr hx)))
      change 0 < min y (minB J) ∧ min y (minB J) ≤ 1 ∧ ∀ x∈y::J,min y (minB J) ≤ x
      refine ⟨lt_min (hJ y (List.mem_cons_self)) h.1,(min_le_right _ _).trans h.2.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h'|h'
      · subst x; exact min_le_left _ _
      · exact (min_le_right _ _).trans (h.2.2 x h')
  obtain ⟨hX,hXX⟩ := hMax L
  obtain ⟨hY,hY₁,hYY⟩ := hMin B hB
  have hXp : 0 < maxL L := by linarith only [hX]
  let u := minB B/maxL L
  have hu : 0<u := div_pos hY hXp
  refine ⟨u,hu,(div_le_iff₀ hXp).2 (by linarith only [hX,hY₁]),?_⟩
  intro C hC ε hε
  have H := mul_le_mul_of_nonneg_right (hXX C hC) hu.le
  have e : maxL L*u=minB B := by unfold u; field_simp [hXp.ne']
  rw [e] at H
  exact H.trans (hYY ε hε)

#print axioms R43_choose_scalar_tolerance
end StrongMaximalEndpoint
