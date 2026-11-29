import StrongMaximal.ChangedActionR43LeftOuter
import StrongMaximal.OuterRightBarrier

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_leftOuter_measurable (μ : ℝ) (N t : ℕ) : Measurable (R43_leftOuter μ N t) := by
  have h := (R43_gammaBump_mono_nonneg N t).1.measurable
  unfold R43_leftOuter R43_leftOuterReal
  fun_prop

theorem R43_leftOuter_initial (μ : ℝ) (N : ℕ) : upperPayoffModel N≤R43_leftOuter μ N 0 := by
  intro x
  unfold upperPayoffModel R43_leftOuter R43_leftOuterReal
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_zero,zero_mul,zero_div,add_zero,R43_gammaBump,R43_affineDeficit]
  by_cases hx : 0<x
  · rw [ite_eq_left hx,ite_eq_left hx]
    linarith only [le_max_right (0:ℝ) (Real.exp (-x)-1+x/(N:ℝ))]
  · simp [hx]

theorem R43_leftOuter_rank_step (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) (N : ℕ) :
    rankActionSupersolution (R43_leftOuter μ N) := by
  intro t x p hp hp1
  obtain ⟨c,hc,H⟩ := R43_residualKernel_matches_increment p x (R43_leftOuter μ N t)
    (R43_leftOuter_measurable μ N t) hp hp1
  rw [H]
  exact R43_leftOuter_step μ hμ N t x c hc

noncomputable def R43_outer (μ : ℝ) (N t : ℕ) (x : ℝ) : ℝ≥0∞ :=
  min (R43_leftOuter μ N t x) (outerRightBarrier N t x)

theorem R43_outer_always_majorant (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) (N : ℕ) :
    upperPayoffModel N≤R43_outer μ N 0 ∧ rankActionSupersolution (R43_outer μ N) := by
  constructor
  · intro x
    exact le_min (R43_leftOuter_initial μ N x) (upperPayoffModel_le_outerRight_zero N x)
  · exact rankActionSupersolution_min (R43_leftOuter_rank_step μ hμ N) (outerRightBarrier_supersolution N)

theorem R43_referencePayoff_le_rankSupersolution {a : ℝ} (ha : 0≤a) (N : ℕ)
    {O : ℕ→ℝ→ℝ≥0∞} (hInit : upperPayoffModel N≤O 0)
    (hStep : rankActionSupersolution O) (t : ℕ) : referencePayoff a N t≤O t := by
  induction t with
  | zero => exact hInit
  | succ t ih =>
    intro r
    let p := Real.exp (-a)
    have hp : 0≤p := (Real.exp_pos _).le
    have hp1 : p≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hm : Measurable (fun z : ℝ => referencePayoff a N t (r-z)) :=
      (measurable_referencePayoff a N t).comp (by fun_prop)
    change (∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw a)≤_
    rw [← quantile_logLaw_exp ha,lintegral_map hm (measurable_quantileLog p)]
    exact (residualKernel_mono p r ih).trans (hStep t r p hp hp1)

theorem R43_reference_le_inner (a ℓ α κ : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ)
    (ha : 0≤a) (hα : 0≤α) (hs : 0 ≤ s t) :
    referencePayoff a N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  have hJ := (R41_poisson_bounds ha ℓ t r).1
  have hf := (R41_referenceDensity_bounds ha t r).1
  have hw : 0≤R41_actualPhase a ℓ α s N t r := by
    unfold R41_actualPhase R41_poissonPotential
    positivity
  have hx : 1≤weightExp (R41_actualPhase a ℓ α s N t r) := by
    unfold weightExp
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hw)
  unfold R43_innerPayoff R41_expPhasePayoff
  calc
    _ = referencePayoff a N t r*1 := by simp
    _ ≤ referencePayoff a N t r*weightExp (R41_actualPhase a ℓ α s N t r) := by gcongr
    _ ≤ _ := le_add_right le_rfl

theorem R43_actual_barrier_initial (a ℓ α κ μ C : ℝ) (s : ℕ→ℝ) (N t : ℕ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hα : 0≤α) (hs : 0 ≤ s t) :
    referencePayoff a N t≤
      gluedSupersolution (fun k => Iic ((k:ℝ)*C)) (R43_outer μ N)
        (R43_innerPayoff a ℓ α κ s N) t := by
  intro x
  have hO := R43_outer_always_majorant μ hμ N
  have HO := R43_referencePayoff_le_rankSupersolution ha N hO.1 hO.2 t x
  have HI := R43_reference_le_inner a ℓ α κ s N t x ha hα hs
  unfold gluedSupersolution
  split_ifs
  · exact le_min HO HI
  · exact HO

#print axioms R43_outer_always_majorant
#print axioms R43_actual_barrier_initial
end StrongMaximalEndpoint
