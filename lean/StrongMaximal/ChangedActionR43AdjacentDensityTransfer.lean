import StrongMaximal.ChangedActionR43AllLeftGaussian

namespace StrongMaximalEndpoint
open Set
open scoped ENNReal

private theorem R43_small_exp_linear (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x-1| ≤ Real.exp 1*|x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=Real.exp) (fun t _ => (Real.hasDerivAt_exp t).differentiableAt)
    (fun t ht => by
      rw [(Real.hasDerivAt_exp t).deriv,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (show t ≤ 1 from ht.2)) (convex_Icc (-1:ℝ) 1)
    (show (0:ℝ)∈Icc (-1:ℝ) 1 from ⟨by norm_num,by norm_num⟩) (abs_le.mp hx)
  simpa only [Real.exp_zero,Real.norm_eq_abs,sub_zero] using h

private theorem R43_signed_MGF_small (a q : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hq : 0 ≤ q) : |actionLogMGF a (-q)| ≤ 5*q := by
  have hd (x : ℝ) (hx : x∈Icc (-q) 0) : HasDerivAt (actionLogMGF a) (saddleMean a x) x :=
    saddleMean_hasDerivAt a x (hx.2.trans_lt (by norm_num))
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by
      rw [(hd x hx).deriv,Real.norm_eq_abs]
      exact R36_signed_saddle_abs_le_five a x ha ha' (hx.2.trans (by norm_num)))
    (convex_Icc (-q) 0) (show (0:ℝ)∈Icc (-q) 0 from ⟨neg_nonpos.mpr hq,le_rfl⟩)
    (show -q∈Icc (-q) 0 from ⟨le_rfl,neg_nonpos.mpr hq⟩)
  have e : actionLogMGF a 0=0 := by rw [actionLogMGF_split a 0 (by norm_num)]; simp
  simpa only [e,Real.norm_eq_abs,sub_zero,abs_neg,abs_of_nonneg hq] using H

private theorem R43_exp_ratio_combine (r x v w : ℝ) (h : |r-1| ≤ v)
    (hx : |x| ≤ w) (hw : w ≤ 1) :
    |Real.exp x*r-1| ≤ Real.exp 1*(v+w) := by
  have hx' := hx.trans hw
  have hE : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self _).trans hx')
  have e : Real.exp x*r-1=Real.exp x*(r-1)+(Real.exp x-1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (add_le_add (mul_le_mul hE h (abs_nonneg _) (Real.exp_pos _).le)
    ((R43_small_exp_linear x hx').trans (mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)))).trans_eq (by ring)

set_option maxHeartbeats 9800000 in
/-- Uniform short-displacement physical density comparison at a common
negative tilt. Includes the actual consecutive MGF factors, not only the
centered Fourier kernels. -/
theorem R43_actual_adjacent_reference_density_ratio :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a μ q x : ℝ) (N n : ℕ),
      0 ≤ a → μ=1+Real.exp (-μ) → 0<N → 0<q → q ≤ 1/12 →
      |(1+q)*a| ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let y := saddleMean a (-q)
      let r := T*y
      let R := ((t+1:ℕ):ℝ)*y
      let W := q*(|x|+10)
      let V := C/T*(|x|+11+(x^2+10)/2)
      let f := R41_referenceDensity a (t+1) R
      let f' := R41_referenceDensity a t (r+x)
      W ≤ 1 → 0<f ∧ |f'/f-1| ≤ Real.exp 1*(V+W) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_adjacent_signed_numerator
  let c := halfNormalFloor/56
  have hc : 0<c := by unfold c; positivity [halfNormalFloor_pos]
  refine ⟨C/c,by positivity,?_⟩
  intro a μ q x N n ha hμ hN hq hq' hscaled hCut hSkew hErr t T y r R W V f f' hW
  let τ := Real.sqrt T
  let τ' := Real.sqrt ((t+1:ℕ):ℝ)
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let G := actualCenteredTiltedDensity a (-q) (n+16)
  let H := actionLogMGF a (-q)
  let X := q*x-q*y-H
  have hθ : -q<1 := by linarith only [hq]
  have ha' : a ≤ 3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+q)*a)] at hscaled
    nlinarith only [hscaled,mul_nonneg hq.le ha]
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hτ : 0<τ := by unfold τ T t; positivity
  have hτ' : 0<τ' := by unfold τ' t; positivity
  have et : n+1+16=t+1 := by unfold t; omega
  have ht : T ≤ ((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t ≤ t+1 by omega)
  have hBig : τ' ≤ 2*τ := by
    unfold τ' τ
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ T)]
    have e : ((t+1:ℕ):ℝ)=T+1 := by unfold T; push_cast; rfl
    rw [e]
    nlinarith only [hT]
  have hCut' : (16:ℝ)^6 ≤ ((n+1+16:ℕ):ℝ) := by rw [et]; exact hCut.trans ht
  have hSkew' : (43:ℝ)^2 ≤ ((n+1+16:ℕ):ℝ) := by rw [et]; exact hSkew.trans ht
  have hErr' : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [et]
    exact hErr.trans (mul_le_mul_of_nonneg_left ht (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hgL : c/τ ≤ G 0 := by
    have J := (R43_signed_centered_bounds a q (n+1) hq hq' hscaled hCut' hSkew' hErr').2.1
    simp only [show n+1+15=n+16 by omega,et] at J
    change halfNormalFloor/28/τ' ≤ G 0 at J
    refine (le_of_eq (show c/τ=halfNormalFloor/28/(2*τ) by unfold c; ring)).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) hτ' hBig).trans J
  have hg0 : 0<G 0 := (by positivity : 0<c/τ).trans_le hgL
  have hg : |g x/G 0-1| ≤ V := by
    have e : g x/G 0-1=(g x-G 0)/G 0 := by rw [sub_div,div_self hg0.ne']
    rw [e,abs_div,abs_of_pos hg0]
    have D := (HC a q x N n hq hq' hscaled hCut hSkew hErr).1
    change |g x-G 0| ≤ _ at D
    refine (div_le_div_of_nonneg_right D hg0.le).trans ?_
    refine (div_le_div_of_nonneg_left ((abs_nonneg _).trans D) (by positivity : 0<c/τ) hgL).trans_eq ?_
    have hτ₂ : τ^2=T := Real.sq_sqrt (by positivity)
    unfold V
    rw [← hτ₂]
    field_simp [hc.ne',hτ.ne'] <;> ring
  have hX : |X| ≤ W := by
    unfold X W
    have H₁ := R36_signed_saddle_abs_le_five a (-q) ha ha' (by linarith only [hq])
    have H₂ := R43_signed_MGF_small a q ha ha' hq.le
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_of_pos hq]
    have H₃ := mul_le_mul_of_nonneg_left H₁ hq.le
    nlinarith only [H₂,H₃]
  have ef := (R43_fixed_left_tilt_displacement a μ q x ha hμ hq (k:=n+15) hN (by omega)).1
  change f'=(actionMGF a (-q)^t*weightExp (q*r)).toReal*Real.exp (q*x)*g x at ef
  have eF := (R43_fixed_left_tilt_displacement a μ q 0 ha hμ hq (k:=n+16) hN (by omega)).1
  change R41_referenceDensity a (t+1) (R+0)=
    (actionMGF a (-q)^(t+1)*weightExp (q*R)).toReal*Real.exp (q*0)*G 0 at eF
  rw [add_zero,mul_zero,Real.exp_zero,mul_one] at eF
  change f=(actionMGF a (-q)^(t+1)*weightExp (q*R)).toReal*G 0 at eF
  rw [show q*r= -(-q)*r by ring,R36_action_likelihood_exponential a (-q) r t hθ] at ef
  rw [show q*R= -(-q)*R by ring,R36_action_likelihood_exponential a (-q) R (t+1) hθ] at eF
  have hf : 0<f := by rw [eF]; exact mul_pos (Real.exp_pos _) hg0
  have e : f'/f=Real.exp X*(g x/G 0) := by
    rw [ef,eF,← mul_assoc,← Real.exp_add,mul_div_mul_comm,← Real.exp_sub]
    congr 2
    unfold X H R T
    push_cast
    ring
  refine ⟨hf,?_⟩
  rw [e]
  exact R43_exp_ratio_combine _ _ _ _ hg hX hW

#print axioms R43_actual_adjacent_reference_density_ratio
end StrongMaximalEndpoint
