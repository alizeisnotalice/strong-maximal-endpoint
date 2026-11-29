import StrongMaximal.ChangedActionR43Floor

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_rank_increment_nonneg_ae {p : ℝ} (hp : 0≤p) (hp1 : p≤1) :
    ∀ᵐ z ∂unitRankUniform, 0≤quantileLog p z := by
  obtain ⟨c,hc,hLaw⟩ := quantile_logLaw hp hp1
  have H := R41_increment_nonneg_ae hc
  rw [← hLaw] at H
  exact (ae_map_iff (measurable_quantileLog p).aemeasurable measurableSet_Ici).1 H

/-- An upper clip at slope C. At time t+1 the inner branch can win only
below slope B. Its predecessors stay in the unforced inner domain if
(t+1)B≤tC; no inner-outer comparison is imposed past the forced clip. -/
theorem R43_clip_step {O I : ℕ→ℝ→ℝ≥0∞} (t : ℕ)
    (B C : ℝ) (hBC : ((t+1:ℕ):ℝ)*B≤(t:ℝ)*C)
    (hOuter : ∀ r p : ℝ, 0≤p → p≤1 → residualKernel p (O t) r≤O (t+1) r)
    (hInterface : ∀ r : ℝ, ((t+1:ℕ):ℝ)*B≤r → r≤((t+1:ℕ):ℝ)*C → O (t+1) r≤I (t+1) r)
    (hInner : ∀ r p : ℝ, 0≤p → p≤1 → r<((t+1:ℕ):ℝ)*B → I (t+1) r<O (t+1) r →
      residualKernel p (fun x => min (O t x) (I t x)) r≤I (t+1) r) :
    ∀ r p : ℝ, 0≤p → p≤1 →
      residualKernel p (gluedSupersolution (fun k => Iic ((k:ℝ)*C)) O I t) r≤
        gluedSupersolution (fun k => Iic ((k:ℝ)*C)) O I (t+1) r := by
  let D := fun k : ℕ => Iic ((k:ℝ)*C)
  let W := gluedSupersolution D O I
  have hW (k : ℕ) (x : ℝ) : W k x≤O k x := by
    unfold W gluedSupersolution
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  intro r p hp hp1
  have Ho : residualKernel p (W t) r≤O (t+1) r :=
    (residualKernel_mono p r (hW t)).trans (hOuter r p hp hp1)
  change _≤W (t+1) r
  by_cases hr : r∈D (t+1)
  · unfold W; rw [gluedSupersolution,if_pos hr]
    refine le_min Ho ?_
    by_cases hi : I (t+1) r<O (t+1) r
    · have hb : r<((t+1:ℕ):ℝ)*B :=
        lt_of_not_ge (fun hn => (not_le_of_gt hi) (hInterface r hn hr))
      refine le_trans ?_ (hInner r p hp hp1 hb hi)
      unfold residualKernel
      apply lintegral_mono_ae
      filter_upwards [R43_rank_increment_nonneg_ae hp hp1] with z hz
      have hd : r-quantileLog p z∈D t := (sub_le_self _ hz).trans (hb.le.trans hBC)
      change W t (r-quantileLog p z) ≤ _
      unfold W; rw [gluedSupersolution,if_pos hd]
    · exact Ho.trans (le_of_not_gt hi)
  · unfold W; rw [gluedSupersolution,if_neg hr]
    exact Ho

/-- Bellman induction starting at a fixed short-time cutoff rather than
demanding that an unshifted inner branch dominates the time-zero payoff. -/
theorem R43_history_bound_from_cutoff {φ : ℝ→ℝ≥0∞} {W : ℕ→ℝ→ℝ≥0∞}
    (t₀ : ℕ)
    (hInit : ∀ (L : List PredictableRankAction), L.length=t₀ → ∀ k h r,
      historyFeedbackValue (fun inc => φ (r-inc)) L k h≤W t₀ (r-historyLogSum k h))
    (hStep : ∀ t≥t₀, ∀ r p : ℝ, 0≤p → p≤1 → residualKernel p (W t) r≤W (t+1) r) :
    ∀ (L : List PredictableRankAction), t₀≤L.length → ∀ k h r,
      historyFeedbackValue (fun inc => φ (r-inc)) L k h≤W L.length (r-historyLogSum k h) := by
  intro L
  induction L with
  | nil =>
    intro hLen k h r
    have hEq : ([] : List PredictableRankAction).length=t₀ := by simpa using (Nat.eq_zero_of_le_zero hLen).symm
    simpa only [hEq] using hInit [] hEq k h r
  | cons a L ih =>
    intro ht k h r
    by_cases hEq : (a::L).length=t₀
    · simpa only [hEq] using hInit (a::L) hEq k h r
    have hLen : t₀≤L.length := by simp only [List.length_cons] at ht hEq; omega
    change (∫⁻ z,historyFeedbackValue (fun inc => φ (r-inc)) L (k+1)
      (Function.update h k (z,quantileLog (a.action k h) z)) ∂unitRankUniform)≤_
    let v := r-historyLogSum k h
    let p := a.action k h
    calc
      _ ≤ residualKernel p (W L.length) v := by
        unfold residualKernel
        refine lintegral_mono fun z => ?_
        have H := ih hLen (k+1) (Function.update h k (z,quantileLog p z)) r
        rw [historyLogSum_new,sub_add_eq_sub_sub] at H
        exact H
      _ ≤ _ := hStep L.length hLen v p (a.allowed k h).1 (a.allowed k h).2

#print axioms R43_rank_increment_nonneg_ae
#print axioms R43_clip_step
#print axioms R43_history_bound_from_cutoff
end StrongMaximalEndpoint
