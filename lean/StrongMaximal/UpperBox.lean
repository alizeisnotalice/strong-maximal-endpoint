import StrongMaximal.RankIteration
import StrongMaximal.RearrangedModular

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal Topology

/-- Strict strong-maximal halo gives strict excess of the literal Bellman
iterate at every positive rank below the halo volume. -/
theorem boxed_strong_halo_supplies_Bellman {k : ℕ}
    {f : (Fin (k+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H L : ℝ} (hH : 0 ≤ H) (hcap : ∀ y, f y ≤ H) (hL : 0 < L)
    (hsp : ∀ j y, |y j| > L → f y = 0)
    {x : ℝ} (hx : 0 < x)
    (hhalo : ENNReal.ofReal x < volume {y | 1 < strongMax (k+1) f y}) :
    1 < rankHorizon (fun y => ENNReal.ofReal (decreasingRank volume f y)) (k+1) x := by
  let l : List (Fin (k+1)) := Finset.univ.toList
  have hld : l.Nodup := Finset.nodup_toList _
  have hAll : l.toFinset = Finset.univ := by simp [l]
  have hl : l.length = k+1 := by simp [l]
  let m := realDirectionIterate l f
  have hbasic := realDirectionIterate_basic l hm hn hH hcap
  have hdom (y : Fin (k+1) → ℝ) : strongMax (k+1) f y ≤ ENNReal.ofReal (m y) := by
    rw [show m = realDirectionIterate l f by rfl, realDirectionIterate_faithful l hm hn hH hcap]
    simpa only [abs_of_nonneg (hn _)] using strongMax_le_directionIterate l hld hAll f hm y
  have hS : {y | 1 < strongMax (k+1) f y} ⊆ {y | (1:ℝ) < m y} := by
    intro y hy
    have hy' : ENNReal.ofReal (1:ℝ) < ENNReal.ofReal (m y) := by
      rw [ENNReal.ofReal_one]
      exact (show 1 < strongMax (k+1) f y from hy).trans_le (hdom y)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hy'
  have hrank : (1:ℝ) < decreasingRank volume m x :=
    (decreasingRank_gt_iff volume hbasic.1 hH hbasic.2.2 x zero_le_one).2
      (hhalo.trans_le (measure_mono hS))
  have hIt := (iterate_direction_rearrangement l hld hm hn hH hcap hL hsp).2 x hx
  rw [hl] at hIt
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hrank
  rw [ENNReal.ofReal_one] at h
  exact h.trans_le hIt

/-- Bounded compact-input version of the literal upper comparison.
This is the integrated halo inequality; no separate positive budget premise
is imposed. The adaptive constant only allows the Markov subclass of the
paper's permissible predictable policies, sufficient for the upper bound. -/
theorem boxed_strong_halo_le_logMarkov_budget {k : ℕ}
    {f : (Fin (k+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H L : ℝ} (hH : 0 ≤ H) (hcap : ∀ y, f y ≤ H) (hL : 0 < L)
    (hsp : ∀ j y, |y j| > L → f y = 0) :
    volume {y | 1 < strongMax (k+1) f y} ≤
      logMarkovR (k+1) * ∫⁻ y, ENNReal.ofReal (Phi (k+1) (f y)) := by
  let B := ∫⁻ y, ENNReal.ofReal (Phi (k+1) (f y))
  let D := volume {y | 1 < strongMax (k+1) f y}
  change D ≤ logMarkovR (k+1) * B
  have hBfin : B ≠ ∞ := by
    let K : Set (Fin (k+1) → ℝ) := Icc (fun _ => -L) (fun _ => L)
    have hmK : MeasurableSet K := isClosed_Icc.measurableSet
    have hcapK : ∀ y, ENNReal.ofReal (Phi (k+1) (f y)) ≤
        K.indicator (fun _ => ENNReal.ofReal (Phi (k+1) H)) y := by
      intro y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal ((Phi_strictMonoOn (k+1)).monotoneOn (hn y) hH (hcap y))
      · rw [Set.indicator_of_notMem hy]
        have he : ∃ i, |y i| > L := by
          by_contra! hh
          exact hy ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩
        obtain ⟨i,hi⟩ := he
        simp [hsp i y hi, Phi_zero]
    have he := lintegral_mono (μ := (volume : Measure (Fin (k+1) → ℝ))) hcapK
    rw [lintegral_indicator hmK, setLIntegral_const] at he
    exact ne_of_lt (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top))
  by_contra! hc
  obtain ⟨x,hx0,hxL,hxD⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hx : 0 < x := ENNReal.ofReal_pos.mp (zero_le.trans_lt hxL)
  have hs := boxed_strong_halo_supplies_Bellman hm hn hH hcap hL hsp hx hxD
  let g := decreasingRank volume f
  have hmod :
      (∫⁻ y in Icc 0 x, profileModular (k+1) g y) ≤ B := by
    have h := rearranged_Phi_le volume (k+1) hm hn hH hcap hx.le
    rw [restrict_Ioc_eq_restrict_Icc] at h
    simpa only [profileModular, g, abs_of_nonneg (decreasingRank_nonneg volume hH hcap _)] using h
  have hr := rank_bellman_modular_le_logMarkovR (k+1) hx
    (decreasingRank_antitone volume hH hcap) (decreasingRank_nonneg volume hH hcap)
    (decreasingRank_le_cap volume hH hcap) hs
  have hle : ENNReal.ofReal x / B ≤ logMarkovR (k+1) :=
    (ENNReal.div_le_div_left hmod _).trans hr
  by_cases h0 : B = 0
  · have hzero : ∀ᵐ y : Fin (k+1) → ℝ ∂volume, f y = 0 := by
      have hmPhi := ENNReal.measurable_ofReal.comp ((measurable_Phi (k+1)).comp hm)
      have hz := (lintegral_eq_zero_iff hmPhi).1 h0
      filter_upwards [hz] with y hy
      exact (Phi_eq_zero_iff _ (hn y)).1 (le_antisymm (ENNReal.ofReal_eq_zero.mp hy)
        (Phi_nonneg _ (hn y)))
    have hstrong (y : Fin (k+1) → ℝ) : strongMax (k+1) f y = 0 := by
      unfold strongMax
      apply le_antisymm (iSup_le fun S => ?_) zero_le
      have h0' : ∀ᵐ z ∂volume.restrict (Icc S.1.lo S.1.hi), ENNReal.ofReal |f z| = 0 := by
        filter_upwards [ae_restrict_of_ae hzero] with z hz
        simp [hz]
      rw [lintegral_congr_ae h0', lintegral_zero, ENNReal.zero_div]
    have hDz : D = 0 := by simp [D,hstrong]
    rw [hDz] at hxD
    exact (not_lt_of_ge zero_le) hxD
  · have htop := (ENNReal.div_le_iff h0 hBfin).mp hle
    exact (not_lt_of_ge htop) hxL

#print axioms boxed_strong_halo_supplies_Bellman
#print axioms boxed_strong_halo_le_logMarkov_budget
end StrongMaximalEndpoint

