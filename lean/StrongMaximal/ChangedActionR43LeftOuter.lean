import StrongMaximal.ChangedActionR43IncrementMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def R43_affineDeficit (N : ℕ) (x : ℝ) : ℝ :=
  if 0<x then max 0 (Real.exp (-x)-1+x/N) else 0

theorem R43_affineDeficit_nonneg (N : ℕ) (x : ℝ) : 0≤R43_affineDeficit N x := by
  unfold R43_affineDeficit
  split_ifs <;> positivity

theorem R43_affineDeficit_mono (N : ℕ) : Monotone (R43_affineDeficit N) := by
  intro x y hxy
  by_cases hx : 0<x
  · have hy : 0<y := hx.trans_le hxy
    let z := x/y
    have hz0 : 0≤z := (div_pos hx hy).le
    have hz1 : z≤1 := (div_le_one hy).2 hxy
    have hz : z*y=x := div_mul_cancel₀ _ hy.ne'
    have H := convexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ (0:ℝ))
      hz0 (sub_nonneg.mpr hz1) (by ring : z+(1-z)=1)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at H
    rw [show z*(-y) = -x by linarith only [hz]] at H
    have hE : Real.exp (-x)-1+x/(N:ℝ)≤z*(Real.exp (-y)-1+y/(N:ℝ)) := by
      have hh : x/(N:ℝ)=z*(y/(N:ℝ)) := by rw [←mul_div_assoc,hz]
      linarith only [H,hh]
    unfold R43_affineDeficit
    rw [ite_eq_left hx,ite_eq_left hy]
    apply max_le (le_max_left _ _)
    refine hE.trans ?_
    let u := Real.exp (-y)-1+y/(N:ℝ)
    change z*u≤ max 0 u
    by_cases hu : 0≤u
    · exact (mul_le_mul_of_nonneg_right hz1 hu).trans (by simp)
    · exact (mul_nonpos_of_nonneg_of_nonpos hz0 (le_of_not_ge hu)).trans (le_max_left _ _)
  · rw [show R43_affineDeficit N x=0 by simp [R43_affineDeficit,hx]]
    exact R43_affineDeficit_nonneg N y

theorem R43_affineDeficit_lower (N : ℕ) (x : ℝ) : x/(N:ℝ)-1≤R43_affineDeficit N x := by
  by_cases hx : 0<x
  · unfold R43_affineDeficit
    rw [ite_eq_left hx]
    exact (by linarith only [Real.exp_pos (-x)] :
      x/(N:ℝ)-1≤Real.exp (-x)-1+x/(N:ℝ)).trans (le_max_right _ _)
  · unfold R43_affineDeficit
    rw [ite_eq_right hx]
    linarith only [div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (Nat.cast_nonneg (α:=ℝ) N)]

noncomputable def R43_gammaBump (N : ℕ) : ℕ→ℝ→ℝ
  | 0 => R43_affineDeficit N
  | t+1 => fun x => ∫ z,R43_gammaBump N t (x-z) ∂incrementLaw 0

theorem R43_gammaBump_mono_nonneg (N t : ℕ) :
    Monotone (R43_gammaBump N t) ∧ ∀ x,0≤R43_gammaBump N t x := by
  induction t with
  | zero => exact ⟨R43_affineDeficit_mono N,R43_affineDeficit_nonneg N⟩
  | succ t ih =>
    have hI (x : ℝ) : Integrable (fun z => R43_gammaBump N t (x-z)) (incrementLaw 0) := by
      refine (integrable_const (R43_gammaBump N t x)).mono'
        ((ih.1.measurable.comp (by fun_prop : Measurable (fun z : ℝ => x-z))).aestronglyMeasurable) ?_
      filter_upwards [R41_increment_nonneg_ae (a:=0) le_rfl] with z hz
      rw [Real.norm_of_nonneg (ih.2 _)]
      exact ih.1 (sub_le_self _ hz)
    constructor
    · intro x y hxy
      exact integral_mono (hI x) (hI y) (fun z => ih.1 (sub_le_sub_right hxy z))
    · intro x
      exact integral_nonneg fun z => ih.2 _

theorem R43_gammaBump_integrable (N t : ℕ) (x c : ℝ) (hc : 0≤c) :
    Integrable (fun z => R43_gammaBump N t (x-z)) (incrementLaw c) := by
  obtain ⟨hM,hN⟩ := R43_gammaBump_mono_nonneg N t
  refine (integrable_const (R43_gammaBump N t x)).mono'
    ((hM.measurable.comp (by fun_prop : Measurable (fun z : ℝ => x-z))).aestronglyMeasurable) ?_
  filter_upwards [R41_increment_nonneg_ae hc] with z hz
  rw [Real.norm_of_nonneg (hN _)]
  exact hM (sub_le_self _ hz)

theorem R43_gammaBump_action_le (N t : ℕ) (x c : ℝ) (hc : 0≤c) :
    (∫ z,R43_gammaBump N t (x-z) ∂incrementLaw c) ≤ R43_gammaBump N (t+1) x := by
  let F := fun z : ℝ => R43_gammaBump N t (x-z)
  let p := Real.exp (-c)
  have hp : 0≤p := (Real.exp_pos _).le
  have hp1 : p≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)
  have hmono := (R43_gammaBump_mono_nonneg N t).1
  have hf : Measurable F := hmono.measurable.comp (by fun_prop)
  have hl : unitRankUniform.map (quantileLog p)=incrementLaw c := quantile_logLaw_exp hc
  have h0 : unitRankUniform.map (quantileLog 1)=incrementLaw 0 := by
    simpa only [neg_zero,Real.exp_zero] using quantile_logLaw_exp (a:=0) (by norm_num)
  have hI : Integrable (F ∘ quantileLog p) unitRankUniform := by
    apply (integrable_map_measure hf.aestronglyMeasurable (measurable_quantileLog p).aemeasurable).mp
    rw [hl]
    exact R43_gammaBump_integrable N t x c hc
  have hI₀ : Integrable (F ∘ quantileLog 1) unitRankUniform := by
    apply (integrable_map_measure hf.aestronglyMeasurable (measurable_quantileLog 1).aemeasurable).mp
    rw [h0]
    exact R43_gammaBump_integrable N t x 0 le_rfl
  change (∫ z,F z ∂incrementLaw c)≤∫ z,F z ∂incrementLaw 0
  rw [← hl,← h0,integral_map (measurable_quantileLog p).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_quantileLog 1).aemeasurable hf.aestronglyMeasurable]
  refine integral_mono_ae hI hI₀ ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
  change z∈Ioo (0:ℝ) 1 at hz
  have he : rankQuantile 1 z=z := by unfold rankQuantile; rw [show ((1:ℝ)+1)*z/2=z by ring]; exact max_eq_left (by linarith only [hz.2])
  have hQ : rankQuantile p z≤z := by
    unfold rankQuantile
    exact max_le (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) hz.1.le])
      (by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hz.2.le)])
  have hQ0 : 0<rankQuantile p z :=
    (by positivity [hz.1] : 0<(1+p)*z/2).trans_le (le_max_left _ _)
  have H := Real.strictMonoOn_log.monotoneOn
    (show rankQuantile p z∈Ioi 0 from hQ0) (show z∈Ioi 0 from hz.1) hQ
  apply hmono
  unfold quantileLog
  rw [he]
  linarith

theorem R43_integral_affine (c u v : ℝ) :
    Integrable (fun z : ℝ => u+v*z) (incrementLaw c) ∧
      (∫ z,u+v*z ∂incrementLaw c)=u+v*actionMean c := by
  obtain ⟨hInt,hM⟩ := R43_increment_mean c
  have hm := hInt.const_mul v
  refine ⟨(integrable_const u).add hm,?_⟩
  rw [integral_add (integrable_const u) hm,integral_const,integral_const_mul,hM]
  simp

theorem R43_gammaBump_affine_lower (N t : ℕ) (x : ℝ) :
    x/(N:ℝ)-1-(t:ℝ)/N ≤ R43_gammaBump N t x := by
  induction t generalizing x with
  | zero => simpa [R43_gammaBump] using R43_affineDeficit_lower N x
  | succ t ih =>
    let A := fun z : ℝ => (x/(N:ℝ)-1-(t:ℝ)/N)+(-(1/(N:ℝ)))*z
    have he (z : ℝ) : A z=(x-z)/(N:ℝ)-1-(t:ℝ)/N := by unfold A; rw [sub_div]; ring
    obtain ⟨hI,hA⟩ := R43_integral_affine 0 (x/(N:ℝ)-1-(t:ℝ)/N) (-(1/(N:ℝ)))
    change _≤∫ z,R43_gammaBump N t (x-z) ∂incrementLaw 0
    have h := integral_mono hI (R43_gammaBump_integrable N t x 0 le_rfl)
      (fun z => by change A z≤_; rw [he]; exact ih (x-z))
    rw [hA,show actionMean 0=1 by simp [actionMean]] at h
    push_cast
    rw [add_div]
    linarith only [h]

noncomputable def R43_leftOuterReal (μ : ℝ) (N t : ℕ) (x : ℝ) : ℝ :=
  1-x/(N:ℝ)+(t:ℝ)*μ/N+R43_gammaBump N t x

noncomputable def R43_leftOuter (μ : ℝ) (N t : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R43_leftOuterReal μ N t x)

theorem R43_leftOuter_nonneg (μ : ℝ) (hμ : 1≤μ) (N t : ℕ) (x : ℝ) :
    0≤R43_leftOuterReal μ N t x := by
  have hp : 0≤((t:ℝ)*(μ-1))/(N:ℝ) := by positivity
  unfold R43_leftOuterReal
  have h := R43_gammaBump_affine_lower N t x
  rw [mul_sub,sub_div,mul_one] at hp
  linarith only [h,hp]

theorem R43_leftOuter_step (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) (N t : ℕ) (x c : ℝ) (hc : 0≤c) :
    (∫⁻ z,R43_leftOuter μ N t (x-z) ∂incrementLaw c)≤R43_leftOuter μ N (t+1) x := by
  let A := fun z : ℝ => (1-x/(N:ℝ)+(t:ℝ)*μ/N)+(1/(N:ℝ))*z
  let B := fun z : ℝ => R43_gammaBump N t (x-z)
  obtain ⟨hIA,hA⟩ := R43_integral_affine c (1-x/(N:ℝ)+(t:ℝ)*μ/N) (1/(N:ℝ))
  have hIB : Integrable B (incrementLaw c) := R43_gammaBump_integrable N t x c hc
  have he (z : ℝ) : R43_leftOuterReal μ N t (x-z)=A z+B z := by
    unfold R43_leftOuterReal A B
    rw [sub_div]
    ring
  have hI : Integrable (fun z => R43_leftOuterReal μ N t (x-z)) (incrementLaw c) := by
    simp_rw [he]; exact hIA.add hIB
  have hμ1 : 1≤μ := by linarith [Real.exp_pos (-μ)]
  unfold R43_leftOuter
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun z => R43_leftOuter_nonneg μ hμ1 N t (x-z))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he]
  have es : (∫ z,A z+B z ∂incrementLaw c)=(∫ z,A z ∂incrementLaw c)+(∫ z,B z ∂incrementLaw c) :=
    integral_add hIA hIB
  rw [es]
  have hb := R43_gammaBump_action_le N t x c hc
  have hcμ : actionMean c≤μ := mean_action_le_mu hμ c
  have hMean := mul_le_mul_of_nonneg_left hcμ (show 0≤1/(N:ℝ) by positivity)
  change (_ : ℝ)≤_
  unfold R43_leftOuterReal
  push_cast
  rw [add_mul,add_div,one_mul]
  change (∫ z,A z ∂incrementLaw c)=_ at hA
  change (∫ z,B z ∂incrementLaw c)≤_ at hb
  simp only [div_eq_mul_inv,one_mul] at hMean hA ⊢
  nlinarith only [hA,hb,hMean]

#print axioms R43_affineDeficit_mono
#print axioms R43_gammaBump_mono_nonneg
#print axioms R43_leftOuter_step
end StrongMaximalEndpoint
