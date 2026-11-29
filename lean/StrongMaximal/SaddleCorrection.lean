import StrongMaximal.RealMGFMatched

namespace StrongMaximalEndpoint

noncomputable def tiltedActionP (a η : ℝ) : ℝ :=
  actionP a*Real.exp (a*η)/(1+actionP a*(Real.exp (a*η)-1))

noncomputable def saddleMean (a η : ℝ) : ℝ := (1-η)⁻¹+a*tiltedActionP a η

noncomputable def matchedEll (a : ℝ) : ℝ := 2*a-actionMean a

noncomputable def exactSaddleCorrection (a η : ℝ) : ℝ :=
  actionP a/8 * η*(1-η)*(saddleMean a η-matchedEll a)^2

private theorem bernoulliDenom_pos (a η : ℝ) :
    0 < 1+actionP a*(Real.exp (a*η)-1) := by
  have h₁ := sub_nonneg.mpr (actionP_le_one a)
  have h₂ := mul_pos (actionP_pos a) (Real.exp_pos (a*η))
  linarith

set_option maxHeartbeats 300000 in
/-- The saddle is the derivative of the true log moment generating
function, not of its approximating cubic. -/
theorem saddleMean_hasDerivAt (a η : ℝ) (hη : η < 1) :
    HasDerivAt (actionLogMGF a) (saddleMean a η) η := by
  let B : ℝ → ℝ := fun t => 1+actionP a*(Real.exp (a*t)-1)
  have hB : HasDerivAt B (actionP a*(Real.exp (a*η)*a)) η := by
    have hh := ((Real.hasDerivAt_exp (a*η)).comp η ((hasDerivAt_id η).const_mul a))
    simpa [B, Function.comp_def] using ((hh.sub_const 1).const_mul (actionP a)).const_add 1
  have hD := ((hasDerivAt_id η).const_sub 1).log (sub_pos.mpr hη).ne'
  have h := (hB.log (bernoulliDenom_pos a η).ne').sub hD
  have hval : actionP a*(Real.exp (a*η)*a)/B η - (-1)/(1-η) = saddleMean a η := by
    unfold saddleMean tiltedActionP B
    simp only [div_eq_mul_inv]

    ring
  rw [← hval]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hη] with t ht
  exact actionLogMGF_split a t ht

/-- Pointwise tilted Bernoulli mean estimate, with explicit quadratic
remainder on nonnegative actions and 0≤aη≤1. -/
theorem tiltedActionP_linear_bound {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hw : a*η ≤ 1) :
    |tiltedActionP a η-actionP a-actionP a*(1-actionP a)*(a*η)| ≤ 3*(a*η)^2 := by
  let p := actionP a
  let w := a*η
  let T := Real.exp w-1
  let B := 1+p*T
  let q := p*(1-p)
  have hp : 0 ≤ p := (actionP_pos a).le
  have hp1 : p ≤ 1 := actionP_le_one a
  have hq : 0 ≤ q := mul_nonneg hp (sub_nonneg.mpr hp1)
  have hq1 : q ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-p ≤ 1) hp).trans (by simpa)
  have h0 : 0 ≤ w := mul_nonneg ha hη
  have hT : 0 ≤ T := by dsimp [T]; linarith [Real.add_one_le_exp w]
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg hp hT]
  have hB0 : 0 < B := by linarith
  have he : tiltedActionP a η-p-q*w = q*((T-w)-p*T*w)/B := by
    unfold tiltedActionP
    change p*Real.exp w/B-p-q*w = _
    field_simp [hB0.ne']
    dsimp [B,T,q]
    ring
  change |tiltedActionP a η-p-q*w| ≤ _
  rw [he, abs_div, abs_mul, abs_of_nonneg hq, abs_of_nonneg hB0.le]
  have hab : |w| ≤ 1 := by rw [abs_of_nonneg h0]; exact hw
  have hTw : |T-w| ≤ w^2 := Real.abs_exp_sub_one_sub_id_le hab
  have hTb : T ≤ 2*w := by
    have hb := Real.abs_exp_sub_one_le hab
    change |T| ≤ 2*|w| at hb
    rwa [abs_of_nonneg hT, abs_of_nonneg h0] at hb
  have hPT : |p*T*w| ≤ 2*w^2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp hT) h0)]
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hp1 hT).trans (by simpa using hTb)) h0
    linarith only [hh]
  have hR : |T-w-p*T*w| ≤ 3*w^2 :=
    (abs_sub (T-w) (p*T*w)).trans (by linarith only [hTw,hPT])
  apply (div_le_iff₀ hB0).2
  exact ((mul_le_mul hq1 hR (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
    (by simpa using mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*w^2 by positivity))

#print axioms saddleMean_hasDerivAt
#print axioms tiltedActionP_linear_bound

theorem saddleMean_quadratic {a η : ℝ} (ha : 0 ≤ a) (ha3 : a ≤ 3)
    (hη : 0 ≤ η) (hη1 : η ≤ 1/12) :
    |saddleMean a η-actionMean a-actionVariance a*η| ≤ 83*η^2 := by
  have hd : 0 < 1-η := by linarith
  have hi : (1-η)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hd]
    linarith
  have he : (1-η)⁻¹-1-η = η^2*(1-η)⁻¹ := by
    field_simp [hd.ne']
    ring
  have h1 : |(1-η)⁻¹-1-η| ≤ 2*η^2 := by
    rw [he, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_pos.mpr hd).le)]
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hw : a*η ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right ha3 hη
    linarith
  have h2 := tiltedActionP_linear_bound ha hη hw
  have h3 : |a*(tiltedActionP a η-actionP a-actionP a*(1-actionP a)*(a*η))|
      ≤ 81*η^2 := by
    rw [abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ 3*(3*(a*η)^2) := mul_le_mul ha3 h2 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        have hs := pow_le_pow_left₀ (mul_nonneg ha hη)
          (mul_le_mul_of_nonneg_right ha3 hη) 2
        nlinarith only [hs]
  rw [show saddleMean a η-actionMean a-actionVariance a*η =
    ((1-η)⁻¹-1-η) +
      a*(tiltedActionP a η-actionP a-actionP a*(1-actionP a)*(a*η)) by
        unfold saddleMean actionMean actionVariance; ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h3])

#print axioms saddleMean_quadratic

noncomputable def saddleOffsetConstant (u : ℝ) : ℝ := 83+2*u^2+91*|u|

theorem matched_saddle_offset_bound {μ u η : ℝ} (hμ : μ = 1+Real.exp (-μ))
    (hη : 0 ≤ η) (ht : η ≤ 1/12) (hu : |u| * η ≤ 1) :
    |saddleMean (μ+u*η) η-matchedEll (μ+u*η)-(μ-2*u)*η| ≤
      saddleOffsetConstant u * η^2 := by
  let a := μ+u*η
  have hm1 : 1 ≤ μ := by linarith [Real.exp_pos (-μ)]
  have hm2 : μ ≤ 2 := by
    have he := Real.exp_le_exp.mpr (show -μ ≤ 0 by linarith)
    rw [Real.exp_zero] at he
    linarith
  have hu0 : |u*η| = |u| * η := by rw [abs_mul, abs_of_nonneg hη]
  have hu1 : |u*η| ≤ 1 := hu0.trans_le hu
  have hu' := abs_le.mp hu1
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [hu'.1]
  have ha3 : a ≤ 3 := by dsimp [a]; linarith [hu'.2]
  have hshift : a-μ = u*η := by dsimp [a]; ring
  have hac : |a-μ| ≤ 1 := by rw [hshift]; exact hu1
  have hs := saddleMean_quadratic ha0 ha3 hη ht
  have hm : |actionMean a-μ| ≤ (u*η)^2 := by
    rw [abs_sub_comm, actionMean_loss_exact hμ, abs_mul, abs_of_pos (actionP_pos a)]
    have he := Real.abs_exp_sub_one_sub_id_le hac
    rw [hshift] at he
    rw [hshift]
    exact (mul_le_mul (actionP_le_one a) he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv : |actionVariance a-μ| ≤ 91*(|u| * η) := by
    have hh := actionVariance_linear_remainder hμ hac
    rw [hshift] at hh
    rw [show actionVariance a-μ =
        (actionVariance a-μ-(μ-1)*(u*η))+(μ-1)*(u*η) by ring]
    have hc : |(μ-1)*(u*η)| ≤ |u| * η := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm1), hu0]
      exact (mul_le_mul_of_nonneg_right (by linarith : μ-1 ≤ 1)
        (mul_nonneg (abs_nonneg u) hη)).trans_eq (one_mul _)
    have hr : (u*η)^2 ≤ |u| * η := by
      rw [← sq_abs (u*η), hu0]
      nlinarith only [mul_nonneg (abs_nonneg u) hη,
        mul_nonneg (mul_nonneg (abs_nonneg u) hη) (sub_nonneg.mpr hu)]
    exact (abs_add_le _ _).trans (by linarith only [hh,hc,hr])
  have hm' : |2*(actionMean a-μ)| ≤ 2*(u*η)^2 := by
    rw [abs_mul, show |(2:ℝ)|=2 by norm_num]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have hv' : |(actionVariance a-μ)*η| ≤ 91*(|u| * η)*η := by
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_right hv hη
  change |saddleMean a η-matchedEll a-(μ-2*u)*η| ≤ _
  rw [show saddleMean a η-matchedEll a-(μ-2*u)*η =
      (saddleMean a η-actionMean a-actionVariance a*η)+2*(actionMean a-μ)+
        (actionVariance a-μ)*η by unfold matchedEll; dsimp [a]; ring]
  have hb : |saddleMean a η-actionMean a-actionVariance a*η + 2*(actionMean a-μ)| ≤
      83*η^2+2*(u*η)^2 := (abs_add_le _ _).trans (add_le_add hs hm')
  exact (abs_add_le _ _).trans ((add_le_add hb hv').trans_eq (by unfold saddleOffsetConstant; ring))

noncomputable def saddleErrorConstant (μ u : ℝ) : ℝ :=
  (saddleOffsetConstant u*(saddleOffsetConstant u+2*|μ-2*u|) +
    (1+2*|u|)*(μ-2*u)^2)/8

set_option maxHeartbeats 400000 in
theorem exactSaddleCorrection_cubic {μ u η : ℝ} (hμ : μ = 1+Real.exp (-μ))
    (hη : 0 ≤ η) (ht : η ≤ 1/12) (hu : |u| * η ≤ 1) :
    |exactSaddleCorrection (μ+u*η) η - actionP μ/8*(μ-2*u)^2*η^3| ≤
      saddleErrorConstant μ u * η^4 := by
  let a := μ+u*η
  let A := saddleMean a η-matchedEll a
  let H := μ-2*u
  let L := saddleOffsetConstant u
  let P := actionP a*(1-η)
  have hL : 0 ≤ L := by unfold L saddleOffsetConstant; positivity
  have hδ : |A-H*η| ≤ L*η^2 := matched_saddle_offset_bound hμ hη ht hu
  have hre : η^2 ≤ η := by nlinarith only [mul_nonneg hη (show 0 ≤ 1-η by linarith)]
  have hSum : |A+H*η| ≤ (L+2*|H|)*η := by
    rw [show A+H*η = (A-H*η)+2*(H*η) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hη, show |(2:ℝ)|=2 by norm_num]
    linarith only [hδ,mul_le_mul_of_nonneg_left hre hL]
  have hA : |A^2-(H*η)^2| ≤ L*(L+2*|H|)*η^3 := by
    rw [show A^2-(H*η)^2 = (A-H*η)*(A+H*η) by ring, abs_mul]
    exact (mul_le_mul hδ hSum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hP0 : 0 ≤ P := mul_nonneg (actionP_pos a).le (by linarith)
  have hP1 : P ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-η ≤ 1) (actionP_pos a).le).trans
      (by simpa using actionP_le_one a)
  have hab : |a-μ| = |u| * η := by
    rw [show a-μ=u*η by dsimp [a]; ring, abs_mul, abs_of_nonneg hη]
  have hd : |P-actionP μ| ≤ (1+2*|u|)*η := by
    rw [show P-actionP μ=(actionP a-actionP μ)-actionP a*η by unfold P; ring]
    refine (abs_sub (actionP a-actionP μ) (actionP a*η)).trans ?_
    have hh := actionP_local_lipschitz (hab.trans_le hu)
    rw [hab] at hh
    rw [abs_of_nonneg (mul_nonneg (actionP_pos a).le hη)]
    linarith only [hh,mul_le_mul_of_nonneg_right (actionP_le_one a) hη]
  have he : exactSaddleCorrection a η-actionP μ/8*H^2*η^3 =
      (η/8)*(P*(A^2-(H*η)^2)+(P-actionP μ)*(H*η)^2) := by
    unfold exactSaddleCorrection A P
    ring
  change |exactSaddleCorrection a η-actionP μ/8*H^2*η^3| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η/8)]
  have h1 : |P*(A^2-(H*η)^2)| ≤ L*(L+2*|H|)*η^3 := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact (mul_le_mul hP1 hA (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : |(P-actionP μ)*(H*η)^2| ≤ (1+2*|u|)*H^2*η^3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (H*η))]
    exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
    (by positivity : 0 ≤ η/8)).trans_eq (by unfold saddleErrorConstant L H; ring)

theorem actionLogMGF_matched_exactSaddle {μ u v η : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (hη : 0 ≤ η) (ht : η ≤ 1/12)
    (hu : |u| * η ≤ 1) (hv : |v| * η ≤ 1) :
    actionLogMGF (μ+v*η) η - actionLogMGF (μ+u*η) η -
      exactSaddleCorrection (μ+u*η) η ≤
      -actionP μ/8*(μ-2*v)^2*η^3 +
      (2107+(11/9:ℝ)*(|u|^3+|v|^3)+45*(u^2+v^2)+(181/6:ℝ)*(|u|+|v|)+
        saddleErrorConstant μ u)*η^4 := by
  have h := actionLogMGF_matched_quartic hμ hη ht hu hv
  have hd := (abs_le.mp (exactSaddleCorrection_cubic hμ hη ht hu)).1
  rw [add_mul]
  linarith only [h,hd]

#print axioms matched_saddle_offset_bound
#print axioms exactSaddleCorrection_cubic
#print axioms actionLogMGF_matched_exactSaddle
end StrongMaximalEndpoint
