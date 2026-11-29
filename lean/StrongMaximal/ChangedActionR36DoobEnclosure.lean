import StrongMaximal.ChangedActionR36PositiveDoob
import StrongMaximal.ChangedActionR36LeftSaddle

namespace StrongMaximalEndpoint
open Set MeasureTheory

/-- All actions, without requiring x to be supplied as a successor saddle:
the right side is found by continuity; the left side uses the true floor. -/
theorem R36_doob_moment_upper_enclosure (a μ c η x : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ht : p+3≤N) (ha : 0 ≤ a) (ha' : a≤3)
    (hμ : μ=1+Real.exp (-μ)) (hc : 0 ≤ c) (hη : 0 ≤ η) (hη' : η≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hLarge : (96*R41_payoffConst*changedActionMomentConst)^2≤2*((p+3:ℕ):ℝ))
    (hx : 0 ≤ x) (hu : x≤((p+4:ℕ):ℝ)*saddleMean a η) :
    let ν := R41_payoffDoob a c N (p+3) x
    let E := fun z : ℝ => z^2*Real.exp (2*(1/16:ℝ)*z)
    Integrable E ν ∧ (∫ z,E z ∂ν)≤R36_positiveMomentConst := by
  intro ν E
  let t := p+3
  let Y := fun u : ℝ => ((t+1:ℕ):ℝ)*saddleMean a u
  have ep : p+4=t+1 := by unfold t; omega
  rw [ep] at hu
  change x≤Y η at hu
  by_cases hl : x≤Y 0
  · have hW : ((p+4:ℕ):ℝ)*(0:ℝ)^2≤4 := by norm_num
    have hF := R36_middle_tilt_predecessor_floor a 0 N hN (p:=p) (by omega) ha ha'
      le_rfl (by norm_num) hCut hSkew hErr hW
    have hm : 0 < Real.exp (-5)*R36_middleTiltFloor :=
      mul_pos (Real.exp_pos _) R36_middleTiltFloor_pos
    have hV : Real.exp (-5)*R36_middleTiltFloor≤(referencePayoff a N t x).toReal :=
      hF.trans (R36_reference_antitone_toReal a hN t hl)
    obtain ⟨hi,hb⟩ := R36_left_doob_quadratic_exp a μ c _ ha hμ hN t ht x hx hc (1/16) le_rfl hm hV
    exact ⟨hi,hb.trans (le_max_left _ _)⟩
  have hy : ContinuousOn Y (Icc 0 η) := by
    intro u hu'
    have h : u<1 := hu'.2.trans_lt (hη'.trans_lt (by norm_num))
    exact ((R41_saddleMean_hasDerivAt_variance a u h).const_mul _).continuousAt.continuousWithinAt
  obtain ⟨u,hu',e⟩ := intermediate_value_Icc hη hy ⟨(lt_of_not_ge hl).le,hu⟩
  have h := R36_positive_doob_quadratic_exp a μ c u hN hp ht ha ha' hμ hc hu'.1 (hu'.2.trans hη')
    hCut hSkew hErr hLarge (1/16) le_rfl
  change Y u=x at e
  change Integrable E (R41_payoffDoob a c N t (Y u)) ∧
    (∫ z,E z ∂R41_payoffDoob a c N t (Y u))≤_ at h
  rw [e] at h
  exact h

#print axioms R36_doob_moment_upper_enclosure
end StrongMaximalEndpoint
