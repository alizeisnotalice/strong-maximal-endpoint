import StrongMaximal.ChangedActionR43SignedAuxThird
import StrongMaximal.ChangedActionR43SignedDensityJets
import StrongMaximal.ChangedActionR43FixedTiltContact
import StrongMaximal.ChangedActionR36MgfReal
import StrongMaximal.ChangedActionR36AuxValue

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

theorem R43_signed_aux_first_three (a θ b : ℝ) (n t : ℕ)
    (ha : |(1-θ)*a|≤3) (hθ : θ<1) (hn : 0<n) :
    ContDiff ℝ 3 (R41_auxPhysicalDensity a θ (n+15) (n+14) t b) := by
  let s := 1-θ
  let G := R41_auxPhysicalDensity (s*a) 0 (n+15) (n+14) t (s*b)
  have e : R41_auxPhysicalDensity a θ (n+15) (n+14) t b=fun y => s*G (s*y) :=
    funext fun y => R36_aux_signed_rate_one a θ b y _ _ _ hθ
  obtain ⟨C,_,H⟩ := R43_aux_spatial_third_full
  have hG : ContDiff ℝ 3 G := (H (s*a) 0 (s*b) n t ha le_rfl (by norm_num) hn).1
  rw [e]
  exact contDiff_const.mul (hG.comp (contDiff_const.mul contDiff_id))

/-- Exact cancellation of the common exponential and the common MGF factor
before spatial differentiation. No derivative of the saddle is taken. -/
theorem R43_actual_aux_ratio_fixed_tilt (a q : ℝ) (n : ℕ) (hq : 0<q) :
    let θ := -q
    let t := n+16
    let r := (t:ℝ)*saddleMean a θ
    let s := 1-θ
    let p := tiltedActionP a θ
    let g := actualCenteredTiltedDensity a θ (n+15)
    let F := fun u : ℝ => s⁻¹^2*R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 u+
      a^2*p*(1-p)*R41_auxPhysicalDensity a θ (n+15) (n+14) t a u
    (fun u => R36_actualPairFullDensity a (n+13) (r+u)/R41_referenceDensity a t (r+u))=F/g := by
  intro θ t r s p g F
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  have hA : 0<A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ)) (weightExp_ne_top _))
  funext u
  have hF : R36_actualPairFullDensity a (n+13) (r+u)=A*Real.exp (-θ*u)*F u := by
    have h := R36_actual_auxiliary_from_centered a θ hθ (n+13) u
    simpa only [A,r,t,s,p,F,show n+13+3=n+16 by omega,show n+13+4=n+17 by omega,
      show n+13+2=n+15 by omega,show n+13+1=n+14 by omega] using h
  have hf : R41_referenceDensity a t (r+u)=A*Real.exp (-θ*u)*g u := by
    have h := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) hθ (-u)
    simpa only [show n+15+1=n+16 by omega,sub_neg_eq_add,neg_neg,mul_neg,neg_mul,A,r,t,g] using h
  change _=F u/g u
  rw [hF,hf,mul_div_mul_left _ _ (mul_pos hA (Real.exp_pos _)).ne']

/-- General quotient recurrence for derivatives at a nonzero center. -/
theorem R43_spatial_ratio_jet_recurrence_at (F G : ℝ→ℝ)
    (hF : ContDiffAt ℝ 3 F 0) (hG : ContDiffAt ℝ 3 G 0) (h₀ : G 0≠0) :
    let R := F/G
    ContDiffAt ℝ 3 R 0 ∧ ∀ j≤3, G 0*iteratedDeriv j R 0=
      iteratedDeriv j F 0-
        ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i R 0*iteratedDeriv (j-i) G 0 := by
  intro R
  have hR : ContDiffAt ℝ 3 R 0 := hF.div hG h₀
  have e : (R*G)=ᶠ[𝓝 0] F := by
    filter_upwards [hG.continuousAt.eventually_ne h₀] with x hx
    change (F x/G x)*G x=F x
    field_simp [hx]
  refine ⟨hR,?_⟩
  intro j hj
  have H : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have h := iteratedDeriv_mul (hR.of_le H) (hG.of_le H)
  rw [e.iteratedDeriv_eq j,Finset.sum_range_succ] at h
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero] at h
  nlinarith only [h]

theorem R43_spatial_ratio_jet_recurrence (F G : ℝ→ℝ)
    (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G) (h₀ : G 0≠0) :
    let R := F/G
    ContDiffAt ℝ 3 R 0 ∧ ∀ j≤3, G 0*iteratedDeriv j R 0=
      iteratedDeriv j F 0-
        ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i R 0*iteratedDeriv (j-i) G 0 :=
  R43_spatial_ratio_jet_recurrence_at F G hF.contDiffAt hG.contDiffAt h₀

#print axioms R43_spatial_ratio_jet_recurrence_at

set_option maxHeartbeats 4500000 in
theorem R43_actual_aux_ratio_spatial_jet (a q : ℝ) (n : ℕ) (hn : 0<n)
    (hq : 0<q) (hq' : q≤1/12) (ha : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let θ := -q
    let t := n+16
    let r := (t:ℝ)*saddleMean a θ
    let s := 1-θ
    let p := tiltedActionP a θ
    let g := actualCenteredTiltedDensity a θ (n+15)
    let F := fun u : ℝ => s⁻¹^2*R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 u+
      a^2*p*(1-p)*R41_auxPhysicalDensity a θ (n+15) (n+14) t a u
    let R := fun u => R36_actualPairFullDensity a (n+13) (r+u)/R41_referenceDensity a t (r+u)
    ContDiffAt ℝ 3 R 0 ∧ ∀ j≤3, g 0*iteratedDeriv j R 0=
      iteratedDeriv j F 0-
        ∑ i ∈ Finset.range j,(j.choose i:ℝ)*iteratedDeriv i R 0*iteratedDeriv (j-i) g 0 := by
  intro θ t r s p g F R
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  have ha' : |(1-θ)*a|≤3 := by unfold θ; rwa [sub_neg_eq_add]
  have h₁ := R43_signed_aux_first_three a θ 0 (n+2) t ha' hθ (by omega)
  simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at h₁
  have h₂ := R43_signed_aux_first_three a θ a n t ha' hθ hn
  have hF : ContDiff ℝ 3 F :=
    (contDiff_const.mul h₁).add (contDiff_const.mul h₂)
  obtain ⟨hg,_⟩ := R43_signed_spatial_density_jets a q n hq.le hq' ha
  have hg' : ContDiff ℝ 3 g := hg.of_le (by norm_num)
  have hd : 0<g 0 := (by positivity [halfNormalFloor_pos] :
    0<halfNormalFloor/28/Real.sqrt ((n+16:ℕ):ℝ)).trans_le
      (R43_signed_centered_bounds a q n hq hq' ha hCut hSkew hErr).2.1
  have e : R=F/g := R43_actual_aux_ratio_fixed_tilt a q n hq
  rw [e]
  exact R43_spatial_ratio_jet_recurrence_at F g hF.contDiffAt hg'.contDiffAt hd.ne'

#print axioms R43_actual_aux_ratio_spatial_jet
#print axioms R43_actual_aux_ratio_fixed_tilt
#print axioms R43_signed_aux_first_three
#print axioms R43_spatial_ratio_jet_recurrence
end StrongMaximalEndpoint
