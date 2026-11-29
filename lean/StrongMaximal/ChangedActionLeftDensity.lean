import StrongMaximal.ChangedActionLeftSplit

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R41_centeredDensity_zero_sup (a : ℝ) (k : ℕ) (hk : 11 ≤ k) (ha : |a| ≤ 3) (x : ℝ) :
    ‖actualCenteredTiltedDensity a 0 k x‖ ≤ R41_densityConst 0/Real.sqrt ((k+1:ℕ):ℝ) := by
  let p := k-2
  have hh : p+2=k := by unfold p; omega
  have hpt : p+3=k+1 := by unfold p; omega
  have d := R41_density_uniform a 0 (p:=p) (by unfold p; omega) ha le_rfl (by norm_num) 0 (by decide) x
  simp only [iteratedDeriv_zero,zero_add,pow_one,hh,hpt] at d
  let s := tiltedStandardDeviation a 0 (k+1)
  have hs : 0 < s := tiltedStandardDeviation_pos a 0 (by omega) (by norm_num)
  have hs2 : ((k+1:ℕ):ℝ) ≤ s^2 := by
    rw [show s^2 = ((k+1:ℕ):ℝ)*tiltedVariance a 0 from tiltedStd_sq a 0 (k+1) (by norm_num)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (tiltedVariance_one_le a 0 le_rfl (by norm_num)) (by positivity : 0 ≤ ((k+1:ℕ):ℝ))
  rw [Real.norm_eq_abs]
  refine d.trans (div_le_div_of_nonneg_left (by unfold R41_densityConst; positivity)
    (by positivity) ?_)
  exact Real.sqrt_le_iff.2 ⟨hs.le,hs2⟩

theorem R41_centeredDensity_left_balanced (a x : ℝ) (k l : ℕ)
    (ha0 : 0 ≤ a) (ha : a ≤ 3) (hx : 0 ≤ x) (hk : 12 ≤ k) (hl : 12 ≤ l)
    (hk' : k+l ≤ 4*k) (hl' : k+l ≤ 4*l) :
    actualCenteredTiltedDensity a 0 (k+l-1) (-x) ≤
      (4*R41_densityConst 0/Real.sqrt ((k+l:ℕ):ℝ)) *
        Real.exp (-x^2/(96*((k+l:ℕ):ℝ))) := by
  let F := actualCenteredTiltedDensity a 0 (k-1)
  let G := actualCenteredTiltedDensity a 0 (l-1)
  let H := actualCenteredTiltedDensity a 0 (k+l-1)
  let A := R41_densityConst 0
  let T := ((k+l:ℕ):ℝ)
  let B := 2*A/Real.sqrt T
  let E := Real.exp (-x^2/(96*T))
  have hA : 0 ≤ A := by unfold A R41_densityConst; positivity
  have hT : 0 < T := by unfold T; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have haz : |a| ≤ 3 := by rwa [abs_of_nonneg ha0]
  have hf : Continuous F := R41_actualCenteredDensity_continuous a 0 (by omega)
  have hg : Continuous G := R41_actualCenteredDensity_continuous a 0 (by omega)
  have hh : Continuous H := R41_actualCenteredDensity_continuous a 0 (by omega)
  have hf0 : ∀ y, 0 ≤ F y := R41_actualCenteredDensity_nonneg a 0 _ (by norm_num)
  have hg0 : ∀ y, 0 ≤ G y := R41_actualCenteredDensity_nonneg a 0 _ (by norm_num)
  have hh0 : ∀ y, 0 ≤ H y := R41_actualCenteredDensity_nonneg a 0 _ (by norm_num)
  have hfI : Integrable F := R41_actualCenteredDensity_integrable a 0 (by omega) (by norm_num)
  have hgI : Integrable G := R41_actualCenteredDensity_integrable a 0 (by omega) (by norm_num)
  have sup (j : ℕ) (hj : 12≤j) (hj' : k+l ≤ 4*j) (y : ℝ) :
      ‖actualCenteredTiltedDensity a 0 (j-1) y‖ ≤ B := by
    have h := R41_centeredDensity_zero_sup a (j-1) (by omega) haz y
    rw [show j-1+1=j by omega] at h
    refine h.trans ?_
    have hjR : 0 < (j:ℝ) := by exact_mod_cast (show 0<j by omega)
    have hle : T ≤ 4*(j:ℝ) := by unfold T; exact_mod_cast hj'
    have hs : Real.sqrt T ≤ 2*Real.sqrt (j:ℝ) := by
      have h := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at h
    unfold B
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left hs hA
    nlinarith only [H]
  have hLaw : volume.withDensity (fun y => ENNReal.ofReal (H y)) =
      volume.withDensity (fun y => ENNReal.ofReal (F y)) ∗ volume.withDensity (fun y => ENNReal.ofReal (G y)) := by
    have hfL := centeredTiltedSum_actual_density a 0 (k:=k-1) (by omega) (by norm_num)
    have hgL := centeredTiltedSum_actual_density a 0 (k:=l-1) (by omega) (by norm_num)
    have hhL := centeredTiltedSum_actual_density a 0 (k:=k+l-1) (by omega) (by norm_num)
    rw [show k-1+1=k by omega] at hfL
    rw [show l-1+1=l by omega] at hgL
    rw [show k+l-1+1=k+l by omega] at hhL
    change _ = _ ∗ _
    rw [← hhL,← hfL,← hgL]
    exact R41_centeredTiltedSum_conv a 0 (by norm_num) k l
  have e := R41_densityConv_pointwise hf hfI hg hh hf0 hg0 hh0 (sup l hl hl') hLaw
  have ht (j : ℕ) (hj : 12≤j) (hjt : j ≤ k+l) :
      (∫ y in Iic (-x/2), actualCenteredTiltedDensity a 0 (j-1) y) ≤ E := by
    rw [R41_setIntegral_actualCenteredDensity a 0 (by omega) (by norm_num) measurableSet_Iic,
      show j-1+1=j by omega]
    have h := R41_centeredSum_left_tail a (x/2) ha0 ha (by positivity) (show 0<j by omega)
    rw [show -(x/2) = -x/2 by ring] at h
    have hkR : 0 < (j:ℝ) := by exact_mod_cast (show 0<j by omega)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
    refine h'.trans (Real.exp_le_exp.mpr ?_)
    have he : -(x/2)^2/(24*(j:ℝ)) = -(x^2/(96*(j:ℝ))) := by ring
    rw [he,neg_div,neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
    have : (j:ℝ) ≤ T := by unfold T; exact_mod_cast hjt
    linarith
  have hm := R41_realDensityConv_split_left hfI hgI hg hf0 hg0
    (fun y => by have H := sup k hk hk' y; rwa [Real.norm_of_nonneg (hf0 y)] at H)
    (fun y => by have H := sup l hl hl' y; rwa [Real.norm_of_nonneg (hg0 y)] at H) x
  change H (-x) ≤ _
  rw [e]
  refine hm.trans ?_
  have H := add_le_add (mul_le_mul_of_nonneg_left (ht k hk (by omega)) hB)
    (mul_le_mul_of_nonneg_left (ht l hl (by omega)) hB)
  refine H.trans_eq ?_
  unfold B A E T
  ring

theorem R41_centeredDensity_left_gaussian (a x : ℝ) (t : ℕ)
    (ha0 : 0 ≤ a) (ha : a ≤ 3) (hx : 0 ≤ x) (ht : 24 ≤ t) :
    actualCenteredTiltedDensity a 0 (t-1) (-x) ≤
      (4*R41_densityConst 0/Real.sqrt (t:ℝ)) * Real.exp (-x^2/(96*(t:ℝ))) := by
  let k := t/2
  let l := t-k
  have h : k+l=t := by dsimp [k,l]; omega
  have hk : 12 ≤ k := by unfold k; omega
  have hl : 12 ≤ l := by dsimp [k,l]; omega
  have hk' : k+l ≤ 4*k := by dsimp [k,l]; omega
  have hl' : k+l ≤ 4*l := by dsimp [k,l]; omega
  simpa only [h] using R41_centeredDensity_left_balanced a x k l ha0 ha hx hk hl hk' hl'

#print axioms R41_centeredDensity_left_gaussian
end StrongMaximalEndpoint
