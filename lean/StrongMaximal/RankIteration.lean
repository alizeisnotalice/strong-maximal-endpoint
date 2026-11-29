import StrongMaximal.IterationSupport

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

noncomputable def realDirectionIterate {n : ℕ} : List (Fin n) →
    ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | i::l, f => realDirection i (realDirectionIterate l f)

theorem realDirectionIterate_basic {n : ℕ} (l : List (Fin n)) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) {H : ℝ} (hH0 : 0 ≤ H)
    (hcap : ∀ x, f x ≤ H) :
    Measurable (realDirectionIterate l f) ∧
      (∀ x, 0 ≤ realDirectionIterate l f x) ∧ (∀ x, realDirectionIterate l f x ≤ H) := by
  induction l with
  | nil => exact ⟨hm,hn,hcap⟩
  | cons i l ih =>
    exact ⟨measurable_realDirection i ih.1, realDirection_nonneg i _,
      realDirection_le_cap i hH0 ih.2.2⟩

theorem realDirectionIterate_unused_support {n : ℕ} (l : List (Fin n))
    {f : (Fin n → ℝ) → ℝ} {L : ℝ} {j : Fin n} (hj : j ∉ l)
    (hsp : ∀ x, |x j| > L → f x = 0) (x : Fin n → ℝ) (hx : |x j| > L) :
    realDirectionIterate l f x = 0 := by
  induction l generalizing x with
  | nil => exact hsp x hx
  | cons i l ih =>
    have hji : j ≠ i := fun h => hj (by simp [h])
    have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
    exact realDirection_preserves_unused_support i j hji (ih hjl) x hx

theorem realDirectionIterate_faithful {n : ℕ} (l : List (Fin n))
    {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H : ℝ} (hH0 : 0 ≤ H) (hcap : ∀ x, f x ≤ H) (x : Fin n → ℝ) :
    ENNReal.ofReal (realDirectionIterate l f x) =
      directionIterate l (fun y => ENNReal.ofReal (f y)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change ENNReal.ofReal (realDirection i (realDirectionIterate l f) x) =
      directionMax i (directionIterate l (fun y => ENNReal.ofReal (f y))) x
    rw [ofReal_realDirection i (realDirectionIterate_basic l hm hn hH0 hcap).2.2 x,
      show (fun y => ENNReal.ofReal (realDirectionIterate l f y)) =
        directionIterate l (fun y => ENNReal.ofReal (f y)) from funext ih]

theorem rankBellman_mono_positive {g f : ℝ → ℝ≥0∞} (hgf : ∀ x > 0, g x ≤ f x)
    {x : ℝ} (hx : 0 < x) : rankBellman g x ≤ rankBellman f x := by
  unfold rankBellman
  refine iSup_mono fun r => iSup_mono fun hr => ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  exact hgf _ (mul_pos hx (quantile_positive_on_seed hr.1 ht.1))

/-- Every directional iteration stays in the class for which the sharp
rearrangement inequality holds, and the sequence is dominated by the
genuine finite-horizon Bellman value. The initial box is Euclidean. -/
theorem iterate_direction_rearrangement {n : ℕ} (l : List (Fin (n+1))) (hl : l.Nodup)
    {f : (Fin (n+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H L : ℝ} (hH0 : 0 ≤ H) (hcap : ∀ x, f x ≤ H) (hL : 0 < L)
    (hsp : ∀ j x, |x j| > L → f x = 0) :
    boxedSuperlevels (realDirectionIterate l f) ∧
    (∀ x > 0, ENNReal.ofReal (decreasingRank volume (realDirectionIterate l f) x) ≤
      rankHorizon (fun y => ENNReal.ofReal (decreasingRank volume f y)) l.length x) := by
  induction l with
  | nil =>
    refine ⟨?_,fun _ _ => le_rfl⟩
    intro s hs
    refine ⟨L,hL,?_⟩
    intro x hx j
    have hpos : 0 < f x := hs.trans hx
    exact le_of_not_gt (fun h => (ne_of_gt hpos) (hsp j x h))
  | cons i l ih =>
    obtain ⟨hi,hld⟩ := List.nodup_cons.mp hl
    obtain ⟨hbox,hstep⟩ := ih hld
    let g := realDirectionIterate l f
    obtain ⟨hgm,hgn,hgcap⟩ := realDirectionIterate_basic l hm hn hH0 hcap
    have hgsp (x : Fin (n+1) → ℝ) (hx : |x i| > L) : g x = 0 :=
      realDirectionIterate_unused_support l hi (hsp i) x hx
    have hgfi (x : Fin (n+1) → ℝ) : Integrable (fun t => g (Function.update x i t)) :=
      bounded_fibre_integrable i hgm hgn hgcap hgsp x
    have hnew : boxedSuperlevels (realDirection i g) :=
      realDirection_boxedSuperlevels i hgm hgn hH0 hgcap hbox hgfi
    refine ⟨hnew,?_⟩
    intro x hx
    have hfinite (s : ℝ) (hs : 0 < s) :
        volume {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (g z)) y} ≠ ∞ := by
      have he : {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (g z)) y} =
          {y | s < realDirection i g y} := by
        apply Set.ext
        intro y
        change (ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (g z)) y) ↔
          s < realDirection i g y
        rw [← ofReal_realDirection i hgcap y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
      rw [he]
      exact hnew.measure_finite s hs
    have hs' : ∀ y, y i ∉ Icc (-L) L → g y = 0 :=
      fun y hy => hgsp y (lt_of_not_ge (fun h => hy (abs_le.mp h)))
    have h1 := directional_rearrangement_le_rankBellman i hgm hgn hH0 hgcap hgfi hs' hfinite hx
    exact h1.trans (rankBellman_mono_positive hstep hx)

#print axioms realDirectionIterate_faithful
#print axioms iterate_direction_rearrangement
end StrongMaximalEndpoint

