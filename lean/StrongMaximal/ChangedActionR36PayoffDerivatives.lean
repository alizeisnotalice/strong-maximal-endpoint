import StrongMaximal.ChangedActionR43EarlyExactTime
import StrongMaximal.ChangedActionR36ExpJet

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

/-- True first and second spatial derivatives of the finite-reference payoff, retaining the linear terminal tail. -/
theorem R36_reference_actual_derivatives (a μ : ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let v := fun x => (referencePayoff a N t x).toReal
    let f := R41_referenceDensity a t
    let D := fun x => R36_exponentialBackward f x
    let H := fun x => R43_leftPrimitive f x
    HasDerivAt v (-D r-(1-H r)/(N:ℝ)) r ∧
    HasDerivAt (deriv v) (D r-(1-1/(N:ℝ))*f r) r := by
  intro v f D H
  have he : v = fun x => (1-x/(N:ℝ)+(t:ℝ)*actionMean a/N)-R43_trueDeficit a N t x := by
    funext x
    unfold v R43_trueDeficit
    ring
  have hd (x : ℝ) : HasDerivAt v (-D x-(1-H x)/(N:ℝ)) x := by
    obtain ⟨hA,_⟩ := R43_trueDeficit_space_jets a μ ha hμ hN ht x
    have hB := (((hasDerivAt_id x).div_const (N:ℝ)).const_sub 1).add_const ((t:ℝ)*actionMean a/N)
    have h := hB.sub hA
    rw [he]
    convert h using 1
    · rfl
    · change (-D x-(1-H x)/(N:ℝ)) = _
      simp only [div_eq_mul_inv]
      unfold D H
      ring
  refine ⟨hd r,?_⟩
  have he' : deriv v=fun x => -(1/(N:ℝ))-deriv (R43_trueDeficit a N t) x := by
    funext x
    rw [(hd x).deriv,(R43_trueDeficit_space_jets a μ ha hμ hN ht x).1.deriv]
    unfold D H
    simp only [div_eq_mul_inv]
    ring
  rw [he']
  have h := (R43_trueDeficit_space_jets a μ ha hμ hN ht r).2.const_sub (-(1/(N:ℝ)))
  convert h using 1
  unfold D f
  ring

theorem R36_survival_le_actual_payoff (a : ℝ) (ha : 0 ≤ a)
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let f := R41_referenceDensity a t
    let v := (referencePayoff a N t r).toReal
    0 ≤ 1-R43_leftPrimitive f r ∧ 1-R43_leftPrimitive f r≤v := by
  intro f v
  obtain ⟨hi,hone⟩ := R43_density_integral_one a ht
  have hf0 (z : ℝ) : 0 ≤ f z := (R41_referenceDensity_bounds ha t z).1
  let W := fun z : ℝ => (upperPayoffModel N (r-z)).toReal*f z
  have hV : v=∫ z,W z := R43_reference_toReal_density a N ht r
  have hiW : Integrable W := by
    by_contra! h
    rw [integral_undef h] at hV
    exact (R36_reference_toReal_finite a hN t r).1.ne' hV
  have hs := integral_add_compl (μ:=volume) (s:=Iic r) measurableSet_Iic hi
  change (∫ z in Iic r,f z)+(∫ z in (Iic r)ᶜ,f z)=∫ z,f z at hs
  change (∫ z,f z)=1 at hone
  rw [hone,compl_Iic] at hs
  have e : 1-R43_leftPrimitive f r=∫ z in Ioi r,f z := by
    unfold R43_leftPrimitive
    linarith only [hs]
  rw [e]
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun z _ => hf0 z),?_⟩
  rw [hV]
  refine (setIntegral_mono_on hi.integrableOn hiW.integrableOn measurableSet_Ioi ?_).trans
    (setIntegral_le_integral hiW (Filter.Eventually.of_forall fun z => mul_nonneg ENNReal.toReal_nonneg (hf0 z)))
  intro z hz
  have hx : r-z≤0 := sub_nonpos.mpr (le_of_lt (show r<z from hz))
  have hn : (r-z)/(N:ℝ)≤0 := div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg _)
  unfold W upperPayoffModel
  rw [ite_eq_right (not_lt_of_ge hx),ENNReal.toReal_ofReal (by linarith only [hn])]
  have h := mul_le_mul_of_nonneg_right (show 1≤1-(r-z)/(N:ℝ) by linarith only [hn]) (hf0 z)
  simpa only [one_mul] using h

theorem R36_actual_reference_deriv_relative (a μ : ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let v := fun x => (referencePayoff a N t x).toReal
    let f := R41_referenceDensity a t
    |deriv v r|/v r ≤ R36_exponentialBackward f r/v r+1/(N:ℝ) := by
  intro v f
  have hp := (R36_reference_toReal_finite a hN t r).1
  obtain ⟨hSurv,hSurv'⟩ := R36_survival_le_actual_payoff a ha hN ht r
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hD : 0 ≤ R36_exponentialBackward f r := by
    unfold R36_exponentialBackward
    apply mul_nonneg (Real.exp_nonneg _)
    exact setIntegral_nonneg measurableSet_Iic (fun z _ => mul_nonneg (Real.exp_nonneg _)
      ((R41_referenceDensity_bounds ha t z).1))
  rw [(R36_reference_actual_derivatives a μ ha hμ hN ht r).1.deriv]
  change |-(R36_exponentialBackward f r)-(1-R43_leftPrimitive f r)/(N:ℝ)|/v r≤_
  have hA : 0 ≤ (1-R43_leftPrimitive f r)/(N:ℝ) := div_nonneg hSurv hN'.le
  rw [abs_of_nonpos (by linarith only [hA,hD]),neg_sub,sub_neg_eq_add,add_div,
    add_comm (((1-R43_leftPrimitive f r)/(N:ℝ))/v r)]
  apply add_le_add le_rfl
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_one hp).mpr hSurv') hN'.le

/-- A weighted reachable phase bound; unlike a logarithmic slope argument this
    does not require monotonicity of the reference score. -/
theorem R36_phase_osc_from_true_jets (a μ ℓ α : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r z κ A B H : ℝ) (hz : 0 ≤ z) (hk : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    (∀ x ∈ Icc (r-z) r, DifferentiableAt ℝ U x) →
    (∀ x ∈ Icc (r-z) r, |U x| ≤ A*v x) →
    (∀ x ∈ Icc (r-z) r, |deriv U x| ≤ B*v r*Real.exp (κ*(r-x))) →
    (∀ x ∈ Icc (r-z) r, |deriv v x| ≤ H*v x*Real.exp (κ*(r-x))) →
    |R41_actualPhase a ℓ α s N t (r-z)-R41_actualPhase a ℓ α s N t r| ≤
      (B+A*H)*z*Real.exp (κ*z) := by
  intro v U hUd hU hB' hH'
  let w := fun x => U x/v x
  let C := (B+A*H)*Real.exp (κ*z)
  have hv (x : ℝ) : 0 < v x := (R36_reference_toReal_finite a hN t x).1
  have hj (x : ℝ) (hx : x∈Icc (r-z) r) :
      HasDerivAt w ((deriv U x*v x-U x*deriv v x)/(v x)^2) x := by
    obtain ⟨hD,_⟩ := R36_reference_actual_derivatives a μ ha hμ hN ht x
    have h' : HasDerivAt v (deriv v x) x := hD.differentiableAt.hasDerivAt
    exact (hUd x hx).hasDerivAt.div h' (hv x).ne'
  have hC (x : ℝ) (hx : x∈Icc (r-z) r) : |deriv w x| ≤ C := by
    rw [(hj x hx).deriv,
      show (deriv U x*v x-U x*deriv v x)/(v x)^2=
        deriv U x/v x-(U x/v x)*(deriv v x/v x) by field_simp [ (hv x).ne'] <;> ring]
    have hvx : v r≤v x := R36_reference_antitone_toReal a hN t hx.2
    have hE : Real.exp (κ*(r-x))≤Real.exp (κ*z) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hx.1]) hk)
    have hB₂ : |deriv U x|/v x≤B*Real.exp (κ*z) := by
      apply (div_le_iff₀ (hv x)).mpr
      calc
        _ ≤ B*v r*Real.exp (κ*(r-x)) := hB' x hx
        _ ≤ B*v r*Real.exp (κ*z) := mul_le_mul_of_nonneg_left hE (mul_nonneg hB (hv r).le)
        _ ≤ (B*Real.exp (κ*z))*v x := by
          rw [mul_right_comm B (v r)]
          exact mul_le_mul_of_nonneg_left hvx (by positivity)
    have hH₂ : |deriv v x|/v x≤H*Real.exp (κ*z) := by
      apply (div_le_iff₀ (hv x)).mpr
      calc
        _ ≤ H*v x*Real.exp (κ*(r-x)) := hH' x hx
        _ ≤ H*v x*Real.exp (κ*z) := mul_le_mul_of_nonneg_left hE (mul_nonneg hH (hv x).le)
        _ = (H*Real.exp (κ*z))*v x := by ring
    have hA₂ : |U x|/v x≤A := (div_le_iff₀ (hv x)).mpr (hU x hx)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_div,abs_div,abs_div,abs_of_pos (hv x)]
    have hP := mul_le_mul hA₂ hH₂ (div_nonneg (abs_nonneg _) (hv x).le) hA
    unfold C
    nlinarith only [hB₂,hP]
  have hx₁ : r-z∈Icc (r-z) r := ⟨le_rfl,sub_le_self _ hz⟩
  have hx₂ : r∈Icc (r-z) r := ⟨sub_le_self _ hz,le_rfl⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hj x hx).differentiableAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hC x hx)
    (convex_Icc _ _) hx₂ hx₁
  simp only [Real.norm_eq_abs] at h
  rw [show r-z-r = -z by ring,abs_neg,abs_of_nonneg hz] at h
  change |w (r-z)-w r|≤_
  exact h.trans_eq (by unfold C; ring)

#print axioms R36_reference_actual_derivatives
#print axioms R36_actual_reference_deriv_relative
#print axioms R36_phase_osc_from_true_jets
end StrongMaximalEndpoint
