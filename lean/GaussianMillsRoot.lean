import GaussianMillsRatio

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1600000

theorem millsDensity_integrable : Integrable millsDensity := by
  have he : millsDensity = fun x => Real.exp (-(1/2:ℝ)*x^2) := by
    funext x; unfold millsDensity; congr 1; ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem paperNormalTail_antitone : Antitone paperNormalTail := by
  intro a b hab
  unfold paperNormalTail millsTail
  have H : (∫ x in Ioi b, millsDensity x) ≤ ∫ x in Ioi a, millsDensity x :=
    setIntegral_mono_set millsDensity_integrable.integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall (Ioi_subset_Ioi hab))
  exact div_le_div_of_nonneg_right H (Real.sqrt_nonneg _)

theorem paperNormalTail_pos (z : ℝ) : 0 < paperNormalTail z := by
  let b := max z 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  apply lt_of_lt_of_le _ (paperNormalTail_antitone (le_max_left z 1))
  have hp : 0 < b*millsDensity b/(1+b^2) := by
    exact div_pos (mul_pos hb (millsDensity_pos _)) (by positivity)
  exact div_pos (hp.trans_le (sharp_mills_bounds hb).1) (by positivity)

theorem paperNormalTail_continuousOn :
    ContinuousOn paperNormalTail (Ici 0) := by
  have hr (z : ℝ) (hz : z∈Ici (0:ℝ)) :
      paperNormalTail z =
        (millsTail 0 - ∫ x in (0:ℝ)..z, millsDensity x)/Real.sqrt (2*Real.pi) := by
    have hpart : Ioc (0:ℝ) z ∪ Ioi z = Ioi 0 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact (show 0≤z from hz).trans_lt h
      · intro hx
        by_cases hz' : x≤z
        · exact Or.inl ⟨hx,hz'⟩
        · exact Or.inr (lt_of_not_ge hz')
    have hdis : Disjoint (Ioc (0:ℝ) z) (Ioi z) :=
      Set.disjoint_left.2 (fun _ ha hb => (not_lt_of_ge ha.2) hb)
    have ha : millsTail 0 = (∫ x in (0:ℝ)..z, millsDensity x)+millsTail z := by
      unfold millsTail
      rw [←hpart,setIntegral_union hdis measurableSet_Ioi
        millsDensity_integrable.integrableOn millsDensity_integrable.integrableOn]
      rw [intervalIntegral.integral_of_le hz]
    rw [paperNormalTail,ha]
    congr 1
    ring
  have hh : Continuous (fun z => (millsTail 0 - ∫ x in (0:ℝ)..z, millsDensity x)/Real.sqrt (2*Real.pi)) :=
    (continuous_const.sub (millsDensity_integrable.continuous_primitive 0)).div_const _
  exact hh.continuousOn.congr hr

/-- The implicit Gaussian centering equation in the manuscript has a unique
strictly positive root for every strictly positive right-hand slope. -/
theorem paperNormalRoot_existsUnique {a : ℝ} (ha : 0<a) :
    ∃! z : ℝ, 0<z ∧ paperNormalTail z = a*z := by
  let b := (paperNormalTail 0+1)/a
  have hb : 0<b := div_pos (by linarith [paperNormalTail_pos 0]) ha
  let G (z : ℝ) := paperNormalTail z-a*z
  have hG : ContinuousOn G (Icc 0 b) := by
    unfold G
    have hh : ContinuousOn paperNormalTail (Icc 0 b) :=
      paperNormalTail_continuousOn.mono (show Icc 0 b ⊆ Ici 0 from fun _ hx => hx.1)
    exact hh.sub (continuous_const.mul continuous_id).continuousOn
  have h0 : 0<G 0 := by unfold G; simpa using paperNormalTail_pos 0
  have hab : a*b = paperNormalTail 0+1 := by unfold b; field_simp [ha.ne']
  have hEnd : G b<0 := by
    have hB := paperNormalTail_antitone hb.le
    unfold G
    linarith only [hB,hab]
  have hI : (0:ℝ)∈Icc (G b) (G 0) := ⟨hEnd.le,h0.le⟩
  obtain ⟨z,hz,hEq⟩ := intermediate_value_Icc' hb.le hG hI
  have hz0 : 0<z := by
    by_contra! hn
    have hen : z=0 := le_antisymm hn hz.1
    rw [hen] at hEq
    linarith
  have hzE : paperNormalTail z=a*z := by unfold G at hEq; linarith
  refine ⟨z,⟨hz0,hzE⟩,?_⟩
  intro y hy
  apply le_antisymm
  · by_contra! hlt
    have hh := paperNormalTail_antitone hlt.le
    rw [hzE,hy.2] at hh
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hlt ha)) hh
  · by_contra! hlt
    have hh := paperNormalTail_antitone hlt.le
    rw [hzE,hy.2] at hh
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hlt ha)) hh

#print axioms paperNormalTail_continuousOn
#print axioms paperNormalRoot_existsUnique
end StrongMaximalEndpoint
