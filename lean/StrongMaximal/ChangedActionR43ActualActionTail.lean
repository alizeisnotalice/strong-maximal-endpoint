import StrongMaximal.ChangedActionR43ActionTailBound

namespace StrongMaximalEndpoint
open Set MeasureTheory

set_option maxHeartbeats 6700000 in
private theorem R43_early_current_active_floor_bound (a μ q b : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N) (hq : 0<q) (hq' : q ≤ 1/12)
    (hGate : 2*(1+q) ≤ (N:ℝ)*q) (hscaled : |(1+q)*a| ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T' := ((t+1:ℕ):ℝ)
    let R := T'*saddleMean a (-q)
    let f := R41_referenceDensity a (t+1) R
    0<f → R43_earlyMillsConst/(T'*q^2) ≤ 1/2 →
    0 ≤ b → b*T'/N ≤ R43_trueDeficit a N (t+1) R → |b*(t:ℝ)/N| ≤ 2*f/q := by
  intro t T' R f hf hM hb hActive
  let M := R43_signedLeftMass N q
  have hMass : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le (R43_signedLeftMass_floor hN hq hGate)
  have hMass' : M ≤ 1/q := (le_div_iff₀ hq).2 (by
    rw [mul_comm]
    exact (R43_contact_q_mass_error N hN hq hGate).2.1)
  have et : n+1+16=t+1 := by unfold t; omega
  have hT : (t:ℝ) ≤ T' := by unfold T'; exact_mod_cast (show t ≤ t+1 by omega)
  have hg := R43_earlyMills_physical a μ q (n+1) N hN ha hμ hq hq' hscaled hGate
    (by simpa only [et] using hCut.trans hT) (by simpa only [et] using hSkew.trans hT)
    (by simpa only [et] using (hErr.trans
      (mul_le_mul_of_nonneg_left hT (by positivity [Real.pi_pos,halfNormalFloor_pos]))))
  simp only [et] at hg
  change |R43_trueDeficit a N (t+1) R/(M*f)-1| ≤ R43_earlyMillsConst/(T'*q^2) at hg
  have hA : R43_trueDeficit a N (t+1) R ≤ (3/2)*(M*f) :=
    (div_le_iff₀ (mul_pos hMass hf)).1 (by linarith only [(abs_le.mp hg).2,hM])
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass' hf.le)
    (show (0:ℝ) ≤ 3/2 by norm_num)
  have HB : (3/2)*(M*f) ≤ 2*f/q := H.trans (by simp only [div_eq_mul_inv]; nlinarith only [show 0 ≤ f*q⁻¹ by positivity])
  rw [abs_of_nonneg (by positivity : 0 ≤ b*(t:ℝ)/N)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hb) (by positivity)).trans
    (hActive.trans (hA.trans HB))

set_option maxHeartbeats 12000000 in
/-- Uniform all-action bound on the part of the true linearized gap
outside the logarithmic proof window, including its constant far-left floor. -/
theorem R43_actual_early_gap_tail
    (P₀ D S : ℝ) (hP₀ : 0 ≤ P₀) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a μ q ℓ α g c L : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0 ≤ a → μ=1+Real.exp (-μ) → 0<N → 0<n → 0<q → q ≤ 1/12 → 0 ≤ c → 0 ≤ L →
      2*(1+q) ≤ (N:ℝ)*q → |(1+q)*a| ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let P := α*(actionP a/8)
      let b := g-(μ-actionMean a)
      0 ≤ P → P ≤ P₀ → 0 ≤ s t → s t ≤ S → |y-ℓ| ≤ D → 1 ≤ T*q^2 →
      R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2) ≤ 1/2 →
      0 ≤ b → b*((t+1:ℕ):ℝ)/N ≤ R43_trueDeficit a N (t+1) R →
      (∀ z≥0, |R43_earlyLinearGap a ℓ α μ g s N t (R-z)| ≤ C*f*(T+z^2)) ∧
      |∫ z in Ioi L,R43_earlyLinearGap a ℓ α μ g s N t (R-z) ∂incrementLaw c| ≤
        C*T*f*Real.exp (-L/8) := by
  obtain ⟨K,hK,HK⟩ := R43_all_left_predecessor_potential_envelope P₀ D S hP₀ hD hS
  let Ca := (128*R41_densityConst 0/(halfNormalFloor/56))*Real.exp (5/12)
  let B := Ca+2*K+2
  have hCa : 0 ≤ Ca := by unfold Ca R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hB : 0 ≤ B := by unfold B; positivity
  let C := (1+16*R41_doobMomentPolyConst)*B
  refine ⟨C,by unfold C; positivity [R41_doobMomentPolyConst_pos],?_⟩
  intro a μ q ℓ α g c L N n s ha hμ hN hn hq hq' hc hL hGate hscaled hCut hSkew hErr
    t T y R f P b hP hP' hs hs' hPhase hScale hM hb hActive
  let F := fun z => R43_earlyLinearGap a ℓ α μ g s N t (R-z)
  let H := fun z => R43_earlyGap a ℓ α μ g s N t (R-z)
  let E := fun z => R43_earlyRemainder a ℓ α s N t (R-z)
  have ht : 2 ≤ t := by unfold t; omega
  have hH : Integrable H (incrementLaw c) :=
    R43_earlyGap_integrable_all_actions a ℓ α μ g c s ha hμ hN ht R hc
  have hUv : Continuous (R41_poissonPotential a ℓ α s t) := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ,t=m+2 := ⟨t-2,by omega⟩
    rw [hm]
    exact (continuous_const.mul (R36_poisson_continuous ha ℓ m)).add
      (continuous_const.mul (R36_density_continuous (t:=m+2) a (by omega)))
  have hU : Integrable (fun z => R41_poissonPotential a ℓ α s t (R-z)) (incrementLaw c) :=
    R36_left_affine_increment_integrable hUv 0 0 (fun x hx => by
      unfold R41_poissonPotential
      rw [(R41_poisson_bounds ha ℓ t x).2.2 hx,(R41_referenceDensity_bounds ha t x).2.2 hx]
      ring) R c hc
  have hV : Integrable (fun z => (referencePayoff a N t (R-z)).toReal) (incrementLaw c) :=
    R36_left_affine_increment_integrable (R36_reference_toReal_continuous a μ ha hμ hN t)
      (1+(t:ℝ)*actionMean a/N) (-(1/(N:ℝ))) (fun x hx => by
        rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]; ring) R c hc
  have hE : Integrable E (incrementLaw c) :=
    ((R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht R hc).sub hV).sub hU
  have hI : Integrable F (incrementLaw c) := hH.add hE
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hGate' : 1 ≤ (N:ℝ)*q := by linarith only [hGate,hq]
  have hf : 0<f := (R43_all_left_predecessor_reference_envelope a μ q 0 N n ha hμ hN hq hq'
    hGate' hscaled hCut hSkew hErr).1
  have hFloor := R43_early_current_active_floor_bound a μ q b N n ha hμ hN hq hq' hGate hscaled
    hCut hSkew hErr hf hM hb hActive
  have hF (z : ℝ) (hz : 0 ≤ z) : |F z| ≤ (B*T*f)+(B*f)*z^2 := by
    let A := R43_trueDeficit a N t (R-z)
    let U := R41_poissonPotential a ℓ α s t (R-z)
    have hA := (R43_all_left_predecessor_reference_envelope a μ q z N n ha hμ hN hq hq'
      hGate' hscaled hCut hSkew hErr).2.2.2
    have ha' : a ≤ 3 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (1+q)*a)] at hscaled
      nlinarith only [hscaled,mul_nonneg hq.le ha]
    have hy := R36_signed_saddle_abs_le_five a (-q) ha ha' (by linarith only [hq])
    have hqy : -q*z+q*y ≤ 5/12 := by
      have H' := mul_le_mul_of_nonneg_left ((le_abs_self y).trans hy) hq.le
      linarith only [H',hq',mul_nonneg hq.le hz]
    have hA' : |A| ≤ Ca*f/q := by
      refine hA.trans ?_
      unfold Ca
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hqy)
        (by unfold R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos])) hq.le).trans_eq (by ring)
    have h := HK a μ q z ℓ α N n s ha hμ hN hn hq hq' hz hGate' hscaled hCut hSkew hErr
      hP hP' hs hs' hPhase hScale
    have hU' : |U| ≤ K*(T+z^2/T+Real.log T)*f := by
      rw [abs_of_nonneg h.1]
      have hx := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hq.le hz] : -q*z ≤ 0)
      exact h.2.1.trans ((mul_le_mul_of_nonneg_left hx (by positivity [Real.log_nonneg hT])).trans_eq (by ring))
    unfold F
    rw [R43_earlyLinearGap_exact]
    change |A-U-b*T/N| ≤ _
    have HT := R43_early_gap_mark_tail_numeric T q z f A U (b*T/N) Ca K 2 hT hq
      (hq'.trans (by norm_num)) hz hf.le hScale hCa hK (by norm_num) hA' hU' hFloor
    exact HT.trans_eq (by unfold B; ring)
  have h := R43_exponential_uniform_action_tail F c L (B*T*f) (B*f) hc hL
    (by positivity) (by positivity) hI hF
  have hK₀ := R41_doobMomentPolyConst_pos.le
  have hT' : B*f ≤ B*T*f := by
    have H := mul_le_mul_of_nonneg_right hT (show 0 ≤ B*f by positivity)
    nlinarith only [H]
  have hBC : B ≤ C := by
    unfold C
    nlinarith only [mul_nonneg (show 0 ≤ 16*R41_doobMomentPolyConst by positivity) hB]
  refine ⟨?_,h.trans ?_⟩
  · intro z hz
    have eq : B*T*f+B*f*z^2=B*f*(T+z^2) := by ring
    exact (hF z hz).trans (eq.le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hf.le) (by positivity)))
  · have J := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (B*T*f)) hT') (show 0 ≤ 8*R41_doobMomentPolyConst by positivity))
      (Real.exp_nonneg (-L/8))
    have J' : (8*R41_doobMomentPolyConst)*(B*T*f+B*f)*Real.exp (-L/8) ≤
        (16*R41_doobMomentPolyConst)*B*T*f*Real.exp (-L/8) := J.trans_eq (by ring)
    have hCB : (16*R41_doobMomentPolyConst)*B ≤ C := by unfold C; nlinarith only [hB]
    exact J'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCB (by positivity)) hf.le) (Real.exp_nonneg _))

#print axioms R43_actual_early_gap_tail
end StrongMaximalEndpoint
