import StrongMaximal.BellmanActions

namespace StrongMaximalEndpoint

open Set MeasureTheory Filter
open scoped ENNReal Topology

structure RankFeedback where
  action : ℝ → ℝ
  measurable_action : Measurable action
  allowed : ∀ x, action x ∈ Icc (0 : ℝ) 1

noncomputable def rankFeedbackStep (a : RankFeedback) (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  rankActionMean g x (a.action x)

noncomputable def rankFeedbackValue (g : ℝ → ℝ≥0∞) : List RankFeedback → ℝ → ℝ≥0∞
  | [] => g
  | a :: L => rankFeedbackStep a (rankFeedbackValue g L)

noncomputable def rankHorizon (g : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0 => g
  | n+1 => rankBellman (rankHorizon g n)

theorem measurable_rankFeedbackStep (a : RankFeedback) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) : Measurable (rankFeedbackStep a g) := by
  have h : Measurable (Function.uncurry fun (x : ℝ) (t : ℝ) =>
      g (x * rankQuantile (a.action x) t)) := by
    change Measurable (fun p : ℝ × ℝ => g (p.1 * rankQuantile (a.action p.1) p.2))
    unfold rankQuantile
    have hma : Measurable (fun p : ℝ × ℝ => a.action p.1) :=
      a.measurable_action.comp measurable_fst
    fun_prop
  exact Measurable.lintegral_prod_right h

theorem measurable_rankFeedbackValue {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (L : List RankFeedback) : Measurable (rankFeedbackValue g L) := by
  induction L with
  | nil => exact hg
  | cons a L ih => exact measurable_rankFeedbackStep a ih

theorem rankHorizon_antitone {g : ℝ → ℝ≥0∞} (hg : Antitone g) (n : ℕ) :
    Antitone (rankHorizon g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact rankBellman_antitone ih

theorem rankHorizon_le_cap {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hcap : ∀ x, g x ≤ c) (n : ℕ) :
    ∀ x, rankHorizon g n x ≤ c := by
  induction n with
  | zero => exact hcap
  | succ n ih => exact rankBellman_le_cap _ ih

theorem rankFeedbackValue_le_horizon (g : ℝ → ℝ≥0∞) (L : List RankFeedback) :
    rankFeedbackValue g L ≤ rankHorizon g L.length := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    intro x
    change rankActionMean (rankFeedbackValue g L) x (a.action x) ≤
      rankBellman (rankHorizon g L.length) x
    calc
      _ ≤ rankActionMean (rankHorizon g L.length) x (a.action x) :=
        lintegral_mono fun t => ih _
      _ ≤ _ := by
        unfold rankBellman
        apply le_iSup_of_le (a.action x)
        exact le_iSup (fun _ : 0 ≤ a.action x ∧ a.action x ≤ 1 =>
          rankActionMean (rankHorizon g L.length) x (a.action x)) (a.allowed x)

theorem quantile_positive_on_seed {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    0 < rankQuantile r t := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  exact div_pos (mul_pos (by linarith) ht) (by norm_num)

theorem exists_rankFeedback_near_horizon {g : ℝ → ℝ≥0∞} (hg : Antitone g)
    {c ε : ℝ≥0∞} (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) (hε : ε ≠ 0) (n : ℕ) :
    ∃ L : List RankFeedback, L.length = n ∧
      ∀ x > 0, rankHorizon g n x ≤ rankFeedbackValue g L x + (n : ℝ≥0∞) * ε := by
  induction n with
  | zero => exact ⟨[],rfl, by simp [rankHorizon, rankFeedbackValue]⟩
  | succ n ih =>
    obtain ⟨L,hL,hs⟩ := ih
    let W := rankHorizon g n
    have hWa : Antitone W := rankHorizon_antitone hg n
    obtain ⟨a,ha,hadm,hclose⟩ := measurable_rank_nearMax W hWa.measurable hWa hc
      (rankHorizon_le_cap hcap n) hε
    let A : RankFeedback := ⟨a, ha, hadm⟩
    refine ⟨A::L, by simp [hL], ?_⟩
    intro x hx
    have hb := (hclose x hx).le
    change rankBellman W x ≤ rankActionMean (rankFeedbackValue g L) x (a x) +
      ((n+1 : ℕ) : ℝ≥0∞) * ε
    have hmean : rankActionMean W x (a x) ≤
        rankActionMean (rankFeedbackValue g L) x (a x) + (n : ℝ≥0∞) * ε := by
      unfold rankActionMean
      calc
        _ ≤ ∫⁻ t, rankFeedbackValue g L (x * rankQuantile (a x) t) + (n : ℝ≥0∞) * ε
            ∂unitRankUniform := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
          exact hs _ (mul_pos hx (quantile_positive_on_seed (hadm x).1 ht.1))
        _ = _ := by
          have hm : Measurable (fun t => rankFeedbackValue g L (x * rankQuantile (a x) t)) :=
            (measurable_rankFeedbackValue hg.measurable L).comp
              ((measurable_rankQuantile _).const_mul _)
          rw [lintegral_add_left hm, lintegral_const, measure_univ, mul_one]
    exact hb.trans (by simpa [Nat.cast_add, add_mul, add_assoc] using add_le_add_left hmean ε)

#print axioms rankFeedbackValue_le_horizon
#print axioms exists_rankFeedback_near_horizon

/-- The finite-horizon value is exactly the supremum of measurable feedback
policies. No extension of the action domain or existence of a measurable
exact maximizer is assumed. Each step uses a fresh unit uniform integral. -/
theorem rankHorizon_eq_feedback_sup {g : ℝ → ℝ≥0∞} (hg : Antitone g)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    rankHorizon g n x =
      ⨆ (L : List RankFeedback) (_ : L.length = n), rankFeedbackValue g L x := by
  let V := ⨆ (L : List RankFeedback) (_ : L.length = n), rankFeedbackValue g L x
  change rankHorizon g n x = V
  apply le_antisymm
  · have hcV : V ≠ ∞ := ne_of_lt ((iSup_le fun L => iSup_le fun hL => by
        have hm := rankFeedbackValue_le_horizon g L x
        rw [hL] at hm
        exact hm.trans (rankHorizon_le_cap hcap n x)).trans_lt (lt_top_iff_ne_top.mpr hc))
    have hcont : Tendsto (fun ε : ℝ≥0∞ => V + (n : ℝ≥0∞) * ε) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 V) := by
      have he : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := nhdsWithin_le_nhds
      have hmul := ENNReal.Tendsto.const_mul (a := (n : ℝ≥0∞)) he
        (Or.inr (ENNReal.natCast_ne_top n))
      have hV : Tendsto (fun _ : ℝ≥0∞ => V) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 V) :=
        tendsto_const_nhds
      have hadd := hV.add hmul
      simpa only [mul_zero, add_zero] using hadd
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hcont
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨L,hL,hbound⟩ := exists_rankFeedback_near_horizon hg hc hcap
      (ne_of_gt (show 0 < ε from hε)) n
    exact (hbound x hx).trans (add_le_add_left
      (le_iSup_of_le L (le_iSup (fun _ : L.length = n => rankFeedbackValue g L x) hL)) _)
  · refine iSup_le fun L => iSup_le fun hL => ?_
    simpa only [hL] using rankFeedbackValue_le_horizon g L x

#print axioms rankHorizon_eq_feedback_sup

end StrongMaximalEndpoint

