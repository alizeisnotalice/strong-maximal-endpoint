import StrongMaximal.ChangedActionR43AssemblyCore

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_upperPayoffModel_antitone (N : ℕ) : Antitone (upperPayoffModel N) := by
  intro x y hxy
  unfold upperPayoffModel
  apply ENNReal.ofReal_le_ofReal
  by_cases hy : 0<y
  · rw [if_pos hy]
    by_cases hx : 0<x
    · rw [if_pos hx]
      exact Real.exp_le_exp.mpr (neg_le_neg hxy)
    · rw [if_neg hx]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)).trans
        (by linarith only [div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (Nat.cast_nonneg (α:=ℝ) N)])
  · rw [if_neg hy,if_neg (not_lt_of_ge (hxy.trans (le_of_not_gt hy)))]
    linarith only [div_le_div_of_nonneg_right hxy (Nat.cast_nonneg (α:=ℝ) N)]

theorem R43_referencePayoff_antitone (a : ℝ) (N t : ℕ) :
    Antitone (referencePayoff a N t) := by
  induction t with
  | zero => exact R43_upperPayoffModel_antitone N
  | succ t ih =>
    intro x y hxy
    exact lintegral_mono fun z => ih (sub_le_sub_right hxy z)

theorem R43_quantile_pointwise_shift {p q z : ℝ} (hp : 0≤p) (hp1 : p≤1)
    (hq : 0≤q) (hq1 : q≤1) (hz : z∈Ioo 0 1) :
    quantileLog p z≤quantileLog q z+4 := by
  have lo (u : ℝ) (hu : 0≤u) : z/2≤rankQuantile u z := by
    unfold rankQuantile
    apply (show z/2≤(1+u)*z/2 by nlinarith only [mul_nonneg hu hz.1.le]).trans
    exact le_max_left _ _
  have hi (u : ℝ) (hu : 0≤u) (hu1 : u≤1) : rankQuantile u z≤z := by
    unfold rankQuantile
    refine max_le ?_ ?_
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) hz.1.le]
    · nlinarith only [mul_nonneg hu (sub_nonneg.mpr hz.2.le)]
  have hpp : 0<rankQuantile p z := (half_pos hz.1).trans_le (lo p hp)
  have hqq : 0<rankQuantile q z := (half_pos hz.1).trans_le (lo q hq)
  have H₁ := (Real.strictMonoOn_log.monotoneOn
    (show z/2∈Ioi 0 from half_pos hz.1) (show rankQuantile p z∈Ioi 0 from hpp)) (lo p hp)
  have H₂ := (Real.strictMonoOn_log.monotoneOn
    (show rankQuantile q z∈Ioi 0 from hqq) (show z∈Ioi 0 from hz.1)) (hi q hq hq1)
  rw [Real.log_div hz.1.ne' (by norm_num : (2:ℝ)≠0)] at H₁
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  unfold quantileLog
  linarith only [H₁,H₂,hlog]

set_option maxHeartbeats 1250000 in
/-- A direct common-rank coupling proves the fixed short-time shift
required by R43, without relying on a Gamma hazard comparison. -/
theorem R43_history_le_shifted_reference (a : ℝ) (ha : 0≤a) (N : ℕ) :
    ∀ (L : List PredictableRankAction) (k : ℕ) (h : RankHistory) (r : ℝ),
      historyFeedbackValue (fun inc => upperPayoffModel N (r-inc)) L k h≤
        referencePayoff a N L.length (r-historyLogSum k h-4*(L.length:ℝ)) := by
  intro L
  induction L with
  | nil => intro k h r; simp [historyFeedbackValue,referencePayoff]
  | cons p L ih =>
    intro k h r
    let v := r-historyLogSum k h-4*((L.length+1:ℕ):ℝ)
    let q := Real.exp (-a)
    have hq0 : 0≤q := (Real.exp_pos _).le
    have hq1 : q≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    let U := referencePayoff a N L.length
    have he : residualKernel q U v = referencePayoff a N (L.length+1) v := by
      have hm : Measurable (fun z : ℝ => U (v-z)) :=
        (measurable_referencePayoff a N L.length).comp (by fun_prop)
      unfold residualKernel
      change _ = ∫⁻ z,U (v-z) ∂incrementLaw a
      rw [← quantile_logLaw_exp ha,lintegral_map hm (measurable_quantileLog _)]
    change (∫⁻ z, historyFeedbackValue (fun inc => upperPayoffModel N (r-inc)) L (k+1)
      (Function.update h k (z,quantileLog (p.action k h) z)) ∂unitRankUniform) ≤ _
    change _ ≤ referencePayoff a N (L.length+1) v
    rw [← he]
    unfold residualKernel
    refine lintegral_mono_ae ?_
    have hAE : ∀ᵐ z ∂unitRankUniform, z∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hAE] with z hz
    let w := p.action k h
    have hw0 : 0≤w := (p.allowed k h).1
    have hw1 : w≤1 := (p.allowed k h).2
    have H := ih (k+1) (Function.update h k (z,quantileLog w z)) r
    rw [historyLogSum_new] at H
    refine H.trans (R43_referencePayoff_antitone a N L.length ?_)
    have hh := R43_quantile_pointwise_shift hw0 hw1 hq0 hq1 hz
    unfold v
    push_cast
    linarith only [hh]

theorem R43_adaptiveU_le_shifted_barrier {W : ℕ→ℝ→ℝ≥0∞} (a : ℝ) (ha : 0≤a)
    (N t₀ : ℕ) (hcut : t₀≤N) (r : ℝ)
    (hInit : ∀ x, referencePayoff a N t₀ x≤W t₀ x)
    (hStep : ∀ t≥t₀, ∀ r p : ℝ, 0≤p → p≤1 → residualKernel p (W t) r≤W (t+1) r) :
    adaptiveU N r≤W N (r-4*(t₀:ℝ)) := by
  let h₀ : ℝ := 4*(t₀:ℝ)
  let V := fun t x => W t (x-h₀)
  have H := R43_history_bound_from_cutoff (φ:=upperPayoffModel N) (W:=V) t₀
    (fun L hL k h x => (R43_history_le_shifted_reference a ha N L k h x).trans (by
      rw [hL]
      exact hInit _))
    (fun t ht x p hp hp1 => by
      unfold V residualKernel
      have he : (fun z => W t (x-quantileLog p z-h₀)) = (fun z => W t ((x-h₀)-quantileLog p z)) := by
        funext z
        congr 1
        ring
      rw [he]
      exact hStep t ht (x-h₀) p hp hp1)
  unfold adaptiveU
  refine iSup_le fun L => iSup_le fun hL => ?_
  have Hb := H L (by rwa [hL]) 0 (fun _ => (0,0)) r
  simpa [hL,historyLogSum,V,h₀] using Hb

#print axioms R43_quantile_pointwise_shift
#print axioms R43_history_le_shifted_reference
#print axioms R43_adaptiveU_le_shifted_barrier
end StrongMaximalEndpoint
