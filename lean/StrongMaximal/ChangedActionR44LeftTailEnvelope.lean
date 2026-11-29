import StrongMaximal.ChangedActionR44AuxPairErrors
import StrongMaximal.ChangedActionR43PhysicalLaplace

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology ENNReal

set_option maxHeartbeats 5000000 in
/-- Uniform relative density decay to the left of any bounded shift
of the actual negative saddle, at the true physical density. -/
theorem R44_actual_left_tail_envelope (M : ℝ) (hM : 0≤M) :
    ∃ K≥0, ∃ n₀ : ℕ, ∀ (a q x : ℝ) (n : ℕ),
      n₀≤n → 0<q → q≤1/12 → |(1+q)*a|≤3 → |x|≤M →
      let t : ℕ := n+16
      let r := (t:ℝ)*saddleMean a (-q)
      let f := R41_referenceDensity a t
      ∀ u : ℝ, f (r+x-u)≤K*f (r+x)*Real.exp (-q*u) := by
  let B := 32*R41_densityConst 0
  let D := 32*R41_densityConst 1
  let k := halfNormalFloor/56
  have hB : 0≤B := by unfold B R41_densityConst; positivity [Real.pi_pos]
  have hD : 0≤D := by unfold D R41_densityConst; positivity [Real.pi_pos]
  have hk : 0<k := by unfold k; positivity [halfNormalFloor_pos]
  let T (n : ℕ) : ℝ := ((n+16:ℕ):ℝ)
  have ht : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 16)
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have hπ : 0<Real.pi*halfNormalFloor := mul_pos Real.pi_pos halfNormalFloor_pos
  have hEvent : ∀ᶠ n : ℕ in atTop, (16:ℝ)^6≤T n ∧ (43:ℝ)^2≤T n ∧
      R41_zeroConst/(Real.pi*halfNormalFloor)≤T n ∧ D*M/k≤Real.sqrt (T n) := by
    filter_upwards [ht.eventually_ge_atTop ((16:ℝ)^6),ht.eventually_ge_atTop ((43:ℝ)^2),
      ht.eventually_ge_atTop (R41_zeroConst/(Real.pi*halfNormalFloor)),
      hs.eventually_ge_atTop (D*M/k)] with n a b c d
    exact ⟨a,b,c,d⟩
  obtain ⟨n₀,H⟩ := eventually_atTop.mp hEvent
  refine ⟨B/k,by positivity,n₀,?_⟩
  intro a q x n hn hq hq' ha hx t r f u
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  have hT : 0<T n := by unfold T; positivity
  have hS : 0<Real.sqrt (T n) := Real.sqrt_pos.2 hT
  obtain ⟨hCut,hSkew,hErr,hCost⟩ := H n hn
  have hErr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*T n := by
    have J := (div_le_iff₀ hπ).1 hErr
    simpa only [mul_comm (T n)] using J
  have h0 := (R43_signed_centered_bounds a q n hq hq' ha hCut hSkew hErr').2.1
  change halfNormalFloor/28/Real.sqrt (T n)≤g 0 at h0
  have h0' : 2*(k/Real.sqrt (T n))≤g 0 := by
    convert h0 using 1
    unfold k
    ring
  have hLip : |g x-g 0|≤k/Real.sqrt (T n) := by
    have J := R44_signed_density_lipschitz a q n hq.le hq' ha x 0
    simp only [sub_zero] at J
    refine J.trans ?_
    change D/T n*|x|≤k/Real.sqrt (T n)
    rw [mul_comm (D/T n) |x|,← mul_div_assoc,mul_comm |x| D]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hD) hT.le).trans ?_
    apply (div_le_iff₀ hT).2
    refine ((div_le_iff₀ hk).1 hCost).trans_eq ?_
    have e := Real.sq_sqrt hT.le
    field_simp [hS.ne']
    nlinarith only [e,congrArg (fun v : ℝ => k*v) e]
  have hg : k/Real.sqrt (T n)≤g x := by
    have J := (abs_le.mp hLip).1
    linarith only [J,h0']
  have hTop : g (x-u)≤B/Real.sqrt (T n) := by
    have J := (R43_signed_spatial_density_jets a q n hq.le hq' ha).2 0 (by decide) (x-u)
    exact (le_abs_self _).trans (by simpa only [iteratedDeriv_zero,zero_add,pow_one] using J)
  have hgJ : g (x-u)≤(B/k)*g x := by
    have J := mul_le_mul_of_nonneg_left hg (div_nonneg hB hk.le)
    refine hTop.trans ?_
    have E : (B/k)*(k/Real.sqrt (T n))=B/Real.sqrt (T n) := by field_simp [hk.ne',hS.ne']
    rwa [E] at J
  let Q := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hsF (v : ℝ) : f (r-v)=Q*Real.exp (-q*v)*g (-v) := by
    have J := R43_actual_left_density_shift a q (k:=n+15) (by omega) hq v
    simpa only [show n+15+1=n+16 by omega,t,r,f,Q,g] using J
  have e₁ : f (r+x-u)=Q*Real.exp (-q*(u-x))*g (x-u) := by
    have J := hsF (u-x)
    rwa [show r-(u-x)=r+x-u by ring,neg_sub] at J
  have e₂ : f (r+x)=Q*Real.exp (q*x)*g x := by
    have J := hsF (-x)
    rwa [sub_neg_eq_add,neg_neg,show -q*(-x)=q*x by ring] at J
  rw [e₁,e₂,show -q*(u-x)=q*x+(-q*u) by ring,Real.exp_add]
  have HH := mul_le_mul_of_nonneg_left hgJ (show 0≤Q*(Real.exp (q*x)*Real.exp (-q*u)) by positivity)
  convert HH using 1 <;> ring

#print axioms R44_actual_left_tail_envelope
end StrongMaximalEndpoint
