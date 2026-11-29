import StrongMaximal.ChangedActionR36CentralJensen

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R36_reference_real_upper_left (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (N t : ℕ) (x : ℝ) :
    (referencePayoff a N t x).toReal ≤ 1+(t:ℝ)*μ/N+max 0 (-x)/(N:ℝ) := by
  have H := R43_referencePayoff_le_rankSupersolution ha N (R43_leftOuter_initial μ N)
    (R43_leftOuter_rank_step μ hμ N) t x
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  change _≤(ENNReal.ofReal (R43_leftOuterReal μ N t x)).toReal at h
  have hμ1 : 1≤μ := by linarith [Real.exp_pos (-μ)]
  rw [ENNReal.toReal_ofReal (R43_leftOuter_nonneg μ hμ1 N t x)] at h
  have hB := R43_gammaBump_leftProbability N t x
  have hP := (R43_leftProbability_data 0 t).2 (x-(N:ℝ)+1)
  have hB' : R43_gammaBump N t x≤ max 0 x/(N:ℝ) :=
    hB.trans ((mul_le_mul_of_nonneg_left hP.2 (show 0≤ max 0 x/(N:ℝ) by positivity)).trans_eq (mul_one _))
  refine h.trans ?_
  unfold R43_leftOuterReal
  have e : (max 0 x)-x=max 0 (-x) := by
    by_cases hx : 0≤x
    · rw [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),sub_self]
    · rw [max_eq_left (le_of_not_ge hx),max_eq_right (neg_nonneg.mpr (le_of_not_ge hx)),zero_sub]
  have e' : (max 0 x)/(N:ℝ)-x/N=max 0 (-x)/(N:ℝ) := by rw [← sub_div,e]
  linarith only [hB',e']

set_option maxHeartbeats 3000000 in
theorem R36_unshifted_left_kernel_integrable (a μ c : ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N : ℕ} (hN : 0<N) (t : ℕ) (ht : t≤N)
    (r : ℝ) (hr : 0≤r) (hc : 0≤c) (k : ℝ) (hk : k≤1/16) :
    let V := fun z => (referencePayoff a N t (r-z)).toReal
    let F := fun z => V z*(z^2*Real.exp (2*k*z))
    Integrable F (incrementLaw c) ∧
      (∫ z,F z ∂incrementLaw c)≤32*R41_doobMomentPolyConst := by
  intro V F
  have hμ0 : 0≤μ := by linarith [Real.exp_pos (-μ)]
  have hμ2 : μ≤2 := by
    have H := Real.exp_le_exp.mpr (neg_nonpos.mpr hμ0)
    rw [Real.exp_zero] at H
    linarith
  have hNN : 1≤(N:ℝ) := by exact_mod_cast hN
  have hTN : (t:ℝ)≤N := by exact_mod_cast ht
  have hNpos : 0<(N:ℝ) := zero_lt_one.trans_le hNN
  have hμN : (t:ℝ)*μ/(N:ℝ)≤2 := by
    apply (div_le_iff₀ hNpos).mpr
    exact (mul_le_mul hTN hμ2 hμ0 hNpos.le).trans_eq (by ring)
  have hA : 0≤R41_doobMomentPolyConst := R41_doobMomentPolyConst_pos.le
  have hBound (z : ℝ) (hz : 0≤z) : |F z|≤(4*R41_doobMomentPolyConst)*Real.exp (z/4) := by
    have hV := R36_reference_real_upper_left a μ ha hμ N t (r-z)
    have hV0 : 0≤V z := ENNReal.toReal_nonneg
    have hg : max 0 (-(r-z))/(N:ℝ)≤z := by
      refine (div_le_div_of_nonneg_right (max_le hz (by linarith)) hNpos.le).trans ?_
      apply (div_le_iff₀ hNpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hNN hz]
    have hV' : V z≤3+z := by
      change V z≤_ at hV
      linarith only [hV,hg,hμN]
    have hPow (j : ℕ) (hj : j≤6) : z^j≤R41_doobMomentPolyConst*Real.exp (z/8) := by
      have h := R41_centered_pow_exp8 (y:=0) (by norm_num) hz j hj
      simpa only [zero_sub,abs_neg,abs_of_nonneg hz] using h
    have hPoly : (3+z)*z^2≤4*R41_doobMomentPolyConst*Real.exp (z/8) := by
      nlinarith only [hPow 2 (by norm_num),hPow 3 (by norm_num)]
    have hE : Real.exp (2*k*z)≤Real.exp (z/8) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hk hz])
    unfold F
    rw [abs_of_nonneg (by positivity [hV0])]
    calc
      _ ≤ ((3+z)*z^2)*Real.exp (2*k*z) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' (sq_nonneg z)) (Real.exp_nonneg _)
      _ ≤ (4*R41_doobMomentPolyConst*Real.exp (z/8))*Real.exp (z/8) :=
        mul_le_mul hPoly hE (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add,show z/8+z/8=z/4 by ring]
  have hMeas : Measurable F := by
    have hV' : Measurable V := ((measurable_referencePayoff a N t).comp
      (by fun_prop : Measurable (fun z : ℝ => r-z))).ennreal_toReal
    unfold F
    fun_prop
  have hBound' (z : ℝ) (hz : 0≤z) : |F z|≤(4*R41_doobMomentPolyConst)*Real.exp ((1/4:ℝ)*z) := by
    rw [show (1/4:ℝ)*z=z/4 by ring]
    exact hBound z hz
  have hInt := tiltedIncrement_expGrowth_integrable c 0 (4*R41_doobMomentPolyConst)
    hc le_rfl (by norm_num) (by positivity) F hMeas hBound'
  have hBd := tiltedIncrement_expGrowth_integral_abs_le c 0 (4*R41_doobMomentPolyConst)
    hc le_rfl (by norm_num) (by positivity) F hMeas hBound'
  rw [R41_tiltedIncrement_zero] at hInt hBd
  exact ⟨hInt,(le_abs_self _).trans (hBd.trans_eq (by ring))⟩

theorem R36_left_of_mean_reference_floor (a : ℝ) (N : ℕ) {p : ℕ} (hp : 3≤p)
    (hN : 0<N) (ha : |a|≤3) (r : ℝ) (hr : r≤((p+3:ℕ):ℝ)*saddleMean a 0)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    R41_zeroTiltFloorConst/2≤(referencePayoff a N (p+3) r).toReal := by
  let t := p+3
  let r₀ := (t:ℝ)*saddleMean a 0
  have H := R41_closed_tilt_payoff_floor a 0 N hp ha le_rfl (by norm_num) hCut hSkew hErr
  simp only [mul_zero,add_zero] at H
  have hv : centeredWeightedPayoff a 0 N t 0=referencePayoff a N t r₀ := by
    have h := referencePayoff_centeredTilt a 0 N t (by norm_num) r₀
    have hm : actionMGF a 0=1 := by simp [actionMGF,weightExp]
    simpa only [hm,one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,ENNReal.ofReal_one,one_mul,
      show r₀-(t:ℝ)*saddleMean a 0=0 by unfold r₀; ring] using h.symm
  rw [hv] at H
  have hp' := ENNReal.toReal_mono (R36_reference_toReal_finite a hN t r₀).2 H
  rw [ENNReal.toReal_ofReal (by positivity [R41_zeroTiltFloorConst_pos])] at hp'
  exact hp'.trans (R36_reference_antitone_toReal a hN t hr)

set_option maxHeartbeats 1500000 in
theorem R36_left_doob_quadratic_exp (a μ c m : ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N : ℕ} (hN : 0<N) (t : ℕ) (ht : t≤N)
    (r : ℝ) (hr : 0≤r) (hc : 0≤c) (k : ℝ) (hk : k≤1/16)
    (hm : 0 < m) (hV : m≤(referencePayoff a N t r).toReal) :
    let ν := R41_payoffDoob a c N t r
    let E := fun z : ℝ => z^2*Real.exp (2*k*z)
    Integrable E ν ∧ (∫ z,E z ∂ν)≤32*R41_doobMomentPolyConst/m := by
  intro ν E
  let V := fun z => referencePayoff a N t (r-z)
  let J := ∫⁻ z,V z ∂incrementLaw c
  let A := 32*R41_doobMomentPolyConst
  have hA : 0≤A := by unfold A; positivity [R41_doobMomentPolyConst_pos]
  have hE (z : ℝ) : 0≤E z := by unfold E; positivity
  have hmE : Measurable E := by unfold E; fun_prop
  have hmJ : m≤J.toReal := by
    have h := lintegral_mono_ae (show ∀ᵐ z ∂incrementLaw c, referencePayoff a N t r≤V z by
      filter_upwards [R41_increment_nonneg_ae hc] with z hz
      exact R43_referencePayoff_antitone a N t (sub_le_self _ hz))
    rw [lintegral_const,measure_univ,mul_one] at h
    have hFin : J≠⊤ := (R41_payoff_kernel_finite_pos a c (1/2) hN t r (by norm_num) (by norm_num)).2
    exact hV.trans (ENNReal.toReal_mono hFin h)
  have hJpos : 0<J.toReal := hm.trans_le hmJ
  obtain ⟨hf,hbd⟩ := R36_unshifted_left_kernel_integrable a μ c ha hμ hN t ht r hr hc k hk
  change Integrable (fun z => (V z).toReal*E z) (incrementLaw c) at hf
  change (∫ z,(V z).toReal*E z ∂incrementLaw c)≤A at hbd
  have hTest := R41_payoffDoob_test a c N t r hmE.ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal (E z) ∂ν) = (∫⁻ z,V z*ENNReal.ofReal (E z) ∂incrementLaw c)/J at hTest
  have eq (z : ℝ) : V z*ENNReal.ofReal (E z)=ENNReal.ofReal ((V z).toReal*E z) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
      (R36_reference_toReal_finite a hN t (r-z)).2]
  simp_rw [eq] at hTest
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall
    fun z => mul_nonneg ENNReal.toReal_nonneg (hE z))] at hTest
  have hJ0 : J≠0 := by intro h; rw [h,ENNReal.toReal_zero] at hJpos; exact (lt_irrefl 0) hJpos
  have hI : Integrable E ν := by
    refine ⟨hmE.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀ z, ‖E z‖=E z from fun z => Real.norm_of_nonneg (hE z)]
    rw [hTest]
    exact ENNReal.div_lt_top ENNReal.ofReal_ne_top hJ0
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hE)] at hTest
  have H := congrArg ENNReal.toReal hTest
  rw [ENNReal.toReal_ofReal (integral_nonneg hE),ENNReal.toReal_div,
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (hE z))] at H
  rw [H]
  exact (div_le_div_of_nonneg_right hbd hJpos.le).trans (div_le_div_of_nonneg_left hA hm hmJ)

#print axioms R36_unshifted_left_kernel_integrable
#print axioms R36_left_of_mean_reference_floor
#print axioms R36_left_doob_quadratic_exp
end StrongMaximalEndpoint
