import StrongMaximal.ChangedActionR43SignedMoments

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal ContDiff

set_option maxHeartbeats 5500000 in
/-- A global translated density bound at a negative saddle. The tilt may
be as large as 1/2 or larger: the compactness restriction is only on the
rescaled rate-one action, not the signed tilt. -/
theorem R43_outer_signed_center_ratio (a q : ℝ) (n : ℕ)
    (hq : 0≤q) (hA : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let C := 28*R41_densityConst 0/halfNormalFloor
    Continuous g ∧ 0<g 0 ∧ ∀ x, |g x|≤C*g 0 := by
  intro g C
  let b := (1+q)*a
  let G := actualCenteredTiltedDensity b 0 (n+15)
  let S := tiltedStandardDeviation b 0 (n+16)
  let T := ((n+16:ℕ):ℝ)
  let τ := Real.sqrt T
  let L := halfNormalFloor/28/τ
  have hθ : -q<1 := by linarith only [hq]
  have hd : 0<1+q := by positivity
  have hS : 0<S := tiltedStandardDeviation_pos b 0 (by omega) (by norm_num)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold T; positivity)
  have hSτ : τ≤S := by
    unfold S τ T tiltedStandardDeviation
    apply Real.sqrt_le_sqrt
    have h := tiltedVariance_one_le b 0 le_rfl (by norm_num)
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (n+16)))
  have hG : Continuous G := by
    have h := (actualCenteredTiltedDensity_higher_bound b 0 (n+13) 0 (by omega) hA le_rfl (by norm_num)).1.continuous
    simpa only [show n+13+2=n+15 by omega] using h
  have hr (x : ℝ) : g x=(1+q)*G ((1+q)*x) := by
    have h := R43_signed_centered_density_rescale a (-q) x (k:=n+15) (by omega) hθ
    simpa only [sub_neg_eq_add,b,G,g] using h
  have hg : Continuous g := by
    rw [funext hr]
    exact continuous_const.mul (hG.comp (by fun_prop))
  have hL' := R41_actual_center_floor b 0 (n+2) hA le_rfl (by norm_num) (by omega)
    (by rwa [show n+2+14=n+16 by omega]) (by rwa [show n+2+14=n+16 by omega])
    (by rwa [show n+2+14=n+16 by omega])
  change halfNormalFloor/28/Real.sqrt ((n+2:ℕ):ℝ)≤G 0 at hL'
  have hLt : 0<Real.sqrt ((n+2:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hLt' : Real.sqrt ((n+2:ℕ):ℝ)≤τ := Real.sqrt_le_sqrt (by
    unfold T; exact_mod_cast (show n+2≤n+16 by omega))
  have hL : L≤G 0 := (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) hLt hLt').trans hL'
  have hLp : 0<L := by unfold L; positivity [halfNormalFloor_pos]
  have hc : 0≤C := by unfold C R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  refine ⟨hg,by rw [hr,mul_zero]; exact mul_pos hd (hLp.trans_le hL),?_⟩
  intro x
  have h := R41_density_uniform b 0 (p:=n+13) (by omega) hA le_rfl (by norm_num) 0 (by norm_num) ((1+q)*x)
  simp only [iteratedDeriv_zero,show n+13+2=n+15 by omega,show n+13+3=n+16 by omega,zero_add,pow_one] at h
  change |G ((1+q)*x)|≤R41_densityConst 0/S at h
  have hC : 0≤R41_densityConst 0 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hE : R41_densityConst 0/τ=C*L := by unfold C L; field_simp [halfNormalFloor_pos.ne',hτ.ne'] <;> ring
  rw [hr x,hr 0,mul_zero,abs_mul,abs_of_pos hd]
  have H := mul_le_mul_of_nonneg_left (h.trans ((div_le_div_of_nonneg_left hC hτ hSτ).trans_eq hE)) hd.le
  exact H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hc) hd.le).trans_eq (by ring))

set_option maxHeartbeats 3600000 in
/-- Finite early-left deficit bound at every admitted negative saddle. -/
theorem R43_outer_deficit_at_negative_saddle (a μ q : ℝ) (n N : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hq : 0<q)
    (hA : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    R43_trueDeficit a N t r≤(28*R41_densityConst 0/halfNormalFloor)/q*R41_referenceDensity a t r := by
  intro t r
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let C := 28*R41_densityConst 0/halfNormalFloor
  let W := R43_signedLeftWeight N q
  let A := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hA₀ : 0≤A := ENNReal.toReal_nonneg
  obtain ⟨hg,hg₀,hSup⟩ := R43_outer_signed_center_ratio a q n hq.le hA hCut hSkew hErr
  have hc : 0≤C := by unfold C R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  have hWi : IntegrableOn (fun u => |W u|) (Ioi (0:ℝ)) := by
    simpa only [pow_zero,one_mul,W] using (R43_signedLeft_abs_moment N 0 hq).1
  have hWc : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  have hI : IntegrableOn (fun u => W u*g (-u)) (Ioi (0:ℝ)) := by
    refine (hWi.mul_const (C*g 0)).mono' (hWc.mul (hg.comp continuous_neg)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hSup _) (abs_nonneg _)
  have hE : IntegrableOn (fun u : ℝ => Real.exp (-q*u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a:= -q) (neg_neg_of_pos hq) 0
  have hB : (∫ u : ℝ in Ioi 0,W u*g (-u))≤C*g 0/q := by
    have h := integral_mono_ae hI (hE.const_mul (C*g 0)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      have h0 : 0≤g (-u) := R41_actualCenteredDensity_nonneg a (-q) (n+15) (by linarith only [hq]) (-u)
      have hW : W u≤Real.exp (-q*u) := by
        unfold W R43_signedLeftWeight
        refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans_eq (one_mul _)
        have H : 0≤u/(N:ℝ) := div_nonneg hu.le (Nat.cast_nonneg _)
        linarith only [H,Real.exp_nonneg (-u)]
      have H := mul_le_mul hW ((le_abs_self (g (-u))).trans (hSup (-u))) h0 (Real.exp_nonneg _)
      exact H.trans_eq (by ring))
    refine h.trans_eq ?_
    rw [integral_const_mul,integral_exp_mul_Ioi (a:= -q) (neg_neg_of_pos hq)]
    simp only [mul_zero,Real.exp_zero,neg_div,div_neg,neg_neg]
    ring
  obtain ⟨hD,hF⟩ := R43_fixed_left_tilt_displacement a μ q 0 ha hμ hq hN (k:=n+15) (by omega)
  simp only [show n+15+1=n+16 by omega,add_zero,mul_zero,Real.exp_zero,mul_one,zero_sub] at hD hF
  change R41_referenceDensity a t r=A*g 0 at hD
  change R43_trueDeficit a N t r=A*(∫ u : ℝ in Ioi 0,W u*g (-u)) at hF
  rw [hD,hF]
  exact (mul_le_mul_of_nonneg_left hB hA₀).trans_eq (by ring)

#print axioms R43_outer_signed_center_ratio
#print axioms R43_outer_deficit_at_negative_saddle
end StrongMaximalEndpoint
