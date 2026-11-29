import StrongMaximal.Rearrangement

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal
section Rearrangement
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pure sharp half of the global directional rearrangement argument.
Once the actual operator has the two verified halo inequalities, the
original Bellman action r=b/D gives the rank bound. -/
theorem decreasingRank_le_rankBellman_of_halos {f m : X → ℝ}
    (hf : Measurable f) (hm : Measurable m) (hn : ∀ y, 0 ≤ f y) {H : ℝ}
    (hH0 : 0 ≤ H) (hHf : ∀ y, f y ≤ H) (hHm : ∀ y, m y ≤ H)
    (hfin : ∀ s > 0, strictDist μ m s ≠ ∞)
    (hbd : ∀ s > 0, strictDist μ f s ≤ strictDist μ m s)
    (hsharp : ∀ s > 0, ENNReal.ofReal s * strictDist μ m s ≤
      (∫⁻ y in {y | s < m y}, ENNReal.ofReal (f y) ∂μ) +
        ∫⁻ y, ENNReal.ofReal (max (f y-s) 0) ∂μ)
    {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (decreasingRank μ m x) ≤
      rankBellman (fun y => ENNReal.ofReal (decreasingRank μ f y)) x := by
  let g := fun y => ENNReal.ofReal (decreasingRank μ f y)
  have hga : Antitone g := fun _ _ h =>
    ENNReal.ofReal_le_ofReal (decreasingRank_antitone μ hH0 hHf h)
  have hgm : Measurable g := hga.measurable
  have hgoal : ∀ s > 0, s < decreasingRank μ m x →
      ENNReal.ofReal s ≤ rankBellman g x := by
    intro s hs hsr
    let D := strictDist μ m s
    let b := strictDist μ f s
    have hDf : D ≠ ∞ := hfin s hs
    have hxb : ENNReal.ofReal x < D :=
      (decreasingRank_gt_iff μ hm hH0 hHm x hs.le).mp hsr
    have hxD : x < D.toReal := by
      rw [← ENNReal.ofReal_toReal hDf] at hxb
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).mp hxb
    have hDt : 0 < D.toReal := hx.trans hxD
    have hle : b ≤ D := hbd s hs
    have hbf : b ≠ ∞ := ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.mpr hDf))
    let r := b.toReal / D.toReal
    have hr0 : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg hDt.le
    have hr1 : r ≤ 1 := (div_le_one hDt).2 (ENNReal.toReal_mono hDf hle)
    have hrD : r * D.toReal = b.toReal := div_mul_cancel₀ _ hDt.ne'
    have hpb := rearrangePrimitive_at_input_halo μ hf hH0 hHf hs hbf
    have hHL := setLIntegral_le_rearrangePrimitive μ hf hn hH0 hHf
      (measurableSet_lt measurable_const hm) hDf
    have hineq := (hsharp s hs).trans (add_le_add_left hHL _)
    change ENNReal.ofReal s * D ≤ rearrangePrimitive μ f D.toReal +
      ∫⁻ y, ENNReal.ofReal (max (f y-s) 0) ∂μ at hineq
    have hden : ENNReal.ofReal ((1+r)*D.toReal) = D + b := by
      rw [add_mul, one_mul, hrD, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hDf, ENNReal.ofReal_toReal hbf]
    have hsum : ENNReal.ofReal s * (D+b) ≤
        rearrangePrimitive μ f D.toReal + rearrangePrimitive μ f b.toReal := by
      rw [hpb, mul_add]
      simpa only [add_assoc, add_left_comm, add_comm] using add_le_add_left hineq (ENNReal.ofReal s*b)
    have hsT : ENNReal.ofReal s ≤ rankActionMean g D.toReal r := by
      unfold rankActionMean
      rw [scaledRank_expectation_eq hr0 hr1 hDt g hgm, hden, hrD]
      apply (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ?_)).mpr hsum
      · exact ne_of_gt ((ENNReal.ofReal_pos.mpr hx).trans hxb |>.trans_le le_self_add)
      · exact ENNReal.add_ne_top.mpr ⟨hDf,hbf⟩
    have ha : rankActionMean g D.toReal r ≤ rankBellman g D.toReal := by
      unfold rankBellman
      exact le_iSup_of_le r (le_iSup (fun _ : 0 ≤ r ∧ r ≤ 1 => rankActionMean g D.toReal r) ⟨hr0,hr1⟩)
    exact (hsT.trans ha).trans (rankBellman_antitone hga hxD.le)
  by_contra! ht
  let c := (rankBellman g x).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have htop : rankBellman g x ≠ ∞ := ne_of_lt (ht.trans_le le_top)
  have hlt : c < decreasingRank μ m x := by
    rw [← ENNReal.ofReal_toReal htop] at ht
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).mp ht
  obtain ⟨s,hcs,hsm⟩ := exists_between hlt
  have hs : 0 < s := hc.trans_lt hcs
  have hb := hgoal s hs hsm
  rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff (show 0 ≤ c from hc)] at hb
  exact (not_lt_of_ge hb) hcs

#print axioms decreasingRank_le_rankBellman_of_halos

end Rearrangement
end StrongMaximalEndpoint
