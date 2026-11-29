import StrongMaximal.ChangedActionR43OuterSaddleMills

namespace StrongMaximalEndpoint
open Set

theorem R43_outer_negative_saddle_exists (a y : ℝ) (ha : 1≤a) (ha' : a≤3/2)
    (hy : 49/50≤y) (hy' : y<saddleMean a 0) :
    ∃ q : ℝ, 0<q ∧ q≤1/2 ∧ y=saddleMean a (-q) ∧
      (saddleMean a 0-y)/2≤q ∧ |(1+q)*a|≤3 := by
  have ha₀ : 0≤a := zero_le_one.trans ha
  have hLeft : saddleMean a (-(1/2:ℝ))≤29/30 := by
    have h₀ := tiltedActionP_closed a (-(1/2:ℝ))
    unfold saddleMean
    rw [h₀]
    have hscale : (1- -(1/2:ℝ))*a=(3/2)*a := by ring
    rw [hscale]
    have hq : 0≤(3/4:ℝ)*a+1 := by positivity
    have hE := pow_le_pow_left₀ hq (Real.add_one_le_exp ((3/4:ℝ)*a)) 2
    rw [pow_two (Real.exp _),← Real.exp_add,show (3/4:ℝ)*a+(3/4)*a=(3/2)*a by ring] at hE
    have hA := mul_le_mul_of_nonneg_right ha ha₀
    have he : (10/3:ℝ)*a≤1+Real.exp ((3/2)*a) := by nlinarith only [hE,hA,ha']
    have hB : a/(1+Real.exp ((3/2)*a))≤3/10 :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [he])
    norm_num at *
    have H : a*(1+Real.exp ((3/2)*a))⁻¹≤3/10 := by rw [← div_eq_mul_inv]; exact hB
    linarith only [H]
  let F := saddleMean a
  have hF : ContinuousOn F (Icc (-(1/2:ℝ)) 0) := by
    intro u hu
    exact (R41_saddleMean_hasDerivAt_variance a u (hu.2.trans_lt (by norm_num))).continuousAt.continuousWithinAt
  have hy₀ : F (-(1/2:ℝ))≤y := hLeft.trans ((by norm_num : (29/30:ℝ)≤49/50).trans hy)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : -(1/2:ℝ)≤0) hF ⟨hy₀,hy'.le⟩
  have hx' : x<0 := by
    by_contra hn
    have H : x=0 := le_antisymm hx.2 (le_of_not_gt hn)
    rw [H] at he
    exact (ne_of_gt hy') he
  have hV (u : ℝ) (hu : u∈Icc x 0) : tiltedVariance a u≤2 := by
    have hu₁ : 0<1-u := by linarith only [hu.2]
    have hi : (1-u)⁻¹≤1 := by
      rw [← one_div]
      exact (div_le_iff₀ hu₁).2 (by linarith only [hu.2])
    have hi₂ := pow_le_pow_left₀ (inv_nonneg.mpr hu₁.le) hi 2
    have ha₂ := pow_le_pow_left₀ ha₀ ha' 2
    let p := tiltedActionP a u
    have hP : p*(1-p)≤1/4 := by nlinarith only [sq_nonneg (p-1/2)]
    have hP₀ : 0≤p*(1-p) := mul_nonneg (tiltedActionP_nonneg a u)
      (sub_nonneg.mpr (tiltedActionP_le_one a u))
    have H := mul_le_mul ha₂ hP hP₀ (by norm_num : (0:ℝ)≤(3/2)^2)
    change (1-u)⁻¹^2+a^2*p*(1-p)≤2
    nlinarith only [H,hi₂]
  let G := fun u : ℝ => 2*u-saddleMean a u
  have hd (u : ℝ) (hu : u∈Icc x 0) : HasDerivAt G (2-tiltedVariance a u) u := by
    have e := ((hasDerivAt_id u).const_mul (2:ℝ)).sub
      (R41_saddleMean_hasDerivAt_variance a u (hu.2.trans_lt (by norm_num)))
    convert e using 1
    · rfl
    · ring
  have hm : MonotoneOn G (Icc x 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact sub_nonneg.mpr (hV u (interior_subset hu))
  have h := hm ⟨le_rfl,hx.2⟩ ⟨hx.2,le_rfl⟩ hx.2
  unfold G at h
  change saddleMean a x=y at he
  rw [he] at h
  refine ⟨-x,by linarith only [hx'],by linarith only [hx.1],by simpa using he.symm,
    by linarith only [h],?_⟩
  rw [abs_of_nonneg (mul_nonneg (show 0≤1+ -x by linarith only [hx']) ha₀)]
  have h := mul_le_mul (show 1+ -x≤3/2 by linarith only [hx.1]) ha' ha₀ (by norm_num : (0:ℝ)≤3/2)
  linarith only [h]

#print axioms R43_outer_negative_saddle_exists
end StrongMaximalEndpoint
