import StrongMaximal.ChangedActionR44AuxCommonError
import StrongMaximal.ChangedActionR43AdjacentActualDeficit
import StrongMaximal.ChangedActionR43AuxRatioJets

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory

/-- The common tilted density has uniform Lipschitz norm of order 1/t. -/
theorem R44_signed_density_lipschitz (a q : ℝ) (n : ℕ)
    (hq : 0≤q) (hq' : q≤1/12) (ha : |(1+q)*a|≤3) (x y : ℝ) :
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    |g x-g y|≤(32*R41_densityConst 1/((n+16:ℕ):ℝ))*|x-y| := by
  intro g
  have hT : 0≤((n+16:ℕ):ℝ) := by positivity
  obtain ⟨hg,H⟩ := R43_signed_spatial_density_jets a q n hq hq' ha
  have hd (v : ℝ) : |deriv g v|≤32*R41_densityConst 1/((n+16:ℕ):ℝ) := by
    have J := H 1 (by decide) v
    rw [iteratedDeriv_one,show (1:ℕ)+1=2 by decide,Real.sq_sqrt hT] at J
    exact J
  have J := Convex.norm_image_sub_le_of_norm_deriv_le (f:=g)
    (fun v _ => hg.differentiable (by decide) v)
    (fun v _ => by rw [Real.norm_eq_abs]; exact hd v)
    (convex_univ : Convex ℝ (univ:Set ℝ)) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using J

set_option maxHeartbeats 4800000 in
/-- Both concrete auxiliary components, measured at the same physical
shift, share one tilted reference density up to absolute O(1/t). -/
theorem R44_aux_pair_error (M : ℝ) (hM : 0≤M) :
    ∃ C≥0, ∀ (a q x : ℝ) (n : ℕ),
      0≤a → a≤3 → 0<q → q≤1/12 → |(1+q)*a|≤3 → |x|≤M →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+18
      let θ := -q
      let g := actualCenteredTiltedDensity a θ (n+17)
      |R41_auxPhysicalDensity a θ (n+19) (n+18) t 0 x-g x| ≤ C/((n+16:ℕ):ℝ) ∧
      |R41_auxPhysicalDensity a θ (n+17) (n+16) t a x-g x| ≤ C/((n+16:ℕ):ℝ) := by
  obtain ⟨A,hA,H⟩ := R43_actual_adjacent_signed_numerator
  let K := 32*R41_densityConst 1
  have hK : 0≤K := by unfold K R41_densityConst; positivity [Real.pi_pos]
  let P := A*(M+11)+(A/2)*(M^2+10)
  have hP : 0≤P := by unfold P; positivity
  refine ⟨K*15+2*P+K*M,by positivity,?_⟩
  intro a q x n ha ha' hq hq' hqa hx hCut hSkew hErr t θ g
  let T := ((n+16:ℕ):ℝ)
  let T' := ((n+17:ℕ):ℝ)
  let T'' := ((n+18:ℕ):ℝ)
  let g₀ := actualCenteredTiltedDensity a θ (n+15)
  let g₁ := actualCenteredTiltedDensity a θ (n+16)
  have hT : 0<T := by unfold T; positivity
  have hT₁ : 1≤T := by unfold T; exact_mod_cast (show 1≤n+16 by omega)
  have hTT' : T≤T' := by unfold T T'; exact_mod_cast (show n+16≤n+17 by omega)
  have hTT'' : T≤T'' := by unfold T T''; exact_mod_cast (show n+16≤n+18 by omega)
  have hT' : 0<T' := hT.trans_le hTT'
  have hT'' : 0<T'' := hT.trans_le hTT''
  have hc (S : ℝ) (hS : T≤S) : T≤(Real.sqrt S)^3 := by
    have hS₀ : 0≤S := hT.le.trans hS
    have h := pow_le_pow_right₀ (Real.one_le_sqrt.2 (hT₁.trans hS)) (show 2≤3 by decide)
    rw [Real.sq_sqrt hS₀] at h
    exact hS.trans h
  have hcT : T≤(Real.sqrt T)^3 := hc T le_rfl
  have hcT' : T≤(Real.sqrt T')^3 := hc T' hTT'
  have hDen (S : ℝ) (hS : T≤(Real.sqrt S)^3) (u : ℝ) (hu : |u|≤M) :
      (A/(Real.sqrt S)^3)*(|u|+11)+((A/(Real.sqrt S)^3)/2)*(u^2+10)≤P/T := by
    have hu₂ : u^2≤M^2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hadd : A*(|u|+11)+(A/2)*(u^2+10)≤P := by
      unfold P
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu (le_rfl : (11:ℝ)≤11)) hA)
        (mul_le_mul_of_nonneg_left (add_le_add hu₂ (le_rfl : (10:ℝ)≤10)) (by positivity))
    calc
      _ = (A*(|u|+11)+(A/2)*(u^2+10))/(Real.sqrt S)^3 := by ring
      _ ≤ P/(Real.sqrt S)^3 := div_le_div_of_nonneg_right hadd (hT.le.trans hS)
      _ ≤ P/T := div_le_div_of_nonneg_left hP hT hS
  have h01 : |g₀ x-g₁ 0|≤P/T :=
    (H a q x 1 n hq hq' hqa hCut hSkew hErr).1.trans (hDen T hcT x hx)
  have h12 : |g₁ 0-g 0|≤P/T := by
    have e₀ : n+1+15=n+16 := by omega
    have e₁ : n+1+16=n+17 := by omega
    have he : R41_zeroConst≤(Real.pi*halfNormalFloor)*T' :=
      hErr.trans (mul_le_mul_of_nonneg_left hTT' (by positivity [Real.pi_pos,halfNormalFloor_pos]))
    have J := (H a q 0 1 (n+1) hq hq' hqa
      (by rw [e₁]; exact hCut.trans hTT') (by rw [e₁]; exact hSkew.trans hTT')
      (by rw [e₁]; exact he)).1
    simp only [e₀,e₁] at J
    exact J.trans (hDen T' hcT' 0 (by simpa only [abs_zero] using hM))
  have h2x : |g 0-g x|≤(K*M)/T := by
    have e₀ : n+2+15=n+17 := by omega
    have e₁ : n+2+16=n+18 := by omega
    have J := R44_signed_density_lipschitz a q (n+2) hq.le hq' hqa 0 x
    simp only [e₀,e₁,zero_sub,abs_neg] at J
    refine J.trans ?_
    change K/T''*|x|≤K*M/T
    rw [mul_comm (K/T'') |x|,← mul_div_assoc,mul_comm |x| K]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hK) hT''.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK hM) hT hTT'')
  have h02 : |g₀ x-g x|≤(2*P+K*M)/T := by
    calc
      _ = |(g₀ x-g₁ 0)+(g₁ 0-g 0)+(g 0-g x)| := by congr 1; ring
      _ ≤ (|g₀ x-g₁ 0|+ |g₁ 0-g 0|)+ |g 0-g x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add h01 h12) h2x).trans_eq (by ring)
  have hY := R36_signed_saddle_abs_le_five a θ ha ha' (by unfold θ; linarith only [hq])
  let D := a+T*saddleMean a θ-T''*saddleMean a θ
  have hD : |D|≤13 := by
    have et : T''=T+2 := by unfold T T''; push_cast; ring
    have e : D=a-2*saddleMean a θ := by unfold D; rw [et]; ring
    rw [e]
    have J := abs_add_le a (-(2*saddleMean a θ))
    rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg ha,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at J
    linarith only [J,hY,ha']
  have h₂ := R44_actual_auxiliary_common_gamma_error a q a n t hq.le hq' hqa x
  have h₂' : |R41_auxPhysicalDensity a θ (n+17) (n+16) t a x-g₀ x|≤K*15/T := by
    refine h₂.trans ?_
    change (K/T)*(2+ |D|)≤K*15/T
    rw [mul_comm (K/T) (2+ |D|),← mul_div_assoc,mul_comm (2+ |D|) K]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hD]) hK) hT.le
  have h₁ : |R41_auxPhysicalDensity a θ (n+19) (n+18) t 0 x-g x|≤K*2/T := by
    have e₀ : n+2+15=n+17 := by omega
    have e₁ : n+2+16=n+18 := by omega
    have e₂ : n+2+17=n+19 := by omega
    have J := R44_actual_auxiliary_common_gamma_error a q 0 (n+2) t hq.le hq' hqa x
    simp only [e₀,e₁,e₂,t,zero_add,sub_self,abs_zero,add_zero] at J
    change _≤K/T''*2 at J
    refine J.trans ?_
    rw [mul_comm (K/T'') (2:ℝ),← mul_div_assoc,mul_comm (2:ℝ) K]
    exact div_le_div_of_nonneg_left (by positivity) hT hTT''
  constructor
  · exact h₁.trans (div_le_div_of_nonneg_right (by nlinarith only [hK,hP,mul_nonneg hK hM]) hT.le)
  · let F := R41_auxPhysicalDensity a θ (n+17) (n+16) t a
    change |F x-g x|≤_
    rw [show F x-g x=(F x-g₀ x)+(g₀ x-g x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h₂' h02).trans_eq (by ring))

#print axioms R44_signed_density_lipschitz
#print axioms R44_aux_pair_error
end StrongMaximalEndpoint
