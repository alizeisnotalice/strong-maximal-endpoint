import StrongMaximal.ChangedActionR36MiddleTiltFloor
import StrongMaximal.ChangedActionDoobExponential

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R36_positiveMomentConst : ℝ :=
  max (32*R41_doobMomentPolyConst/(Real.exp (-5)*R36_middleTiltFloor))
    (R41_doobMomentPolyConst*(16*(R41_densityConst 0/R41_floorConst)))

theorem R36_positive_doob_quadratic_exp (a μ c θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ht : p+3≤N) (ha0 : 0 ≤ a) (ha : a≤3)
    (hμ : μ=1+Real.exp (-μ)) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hLarge : (96*R41_payoffConst*changedActionMomentConst)^2≤2*((p+3:ℕ):ℝ))
    (k : ℝ) (hk : k≤1/16) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let ν := R41_payoffDoob a c N t r
    let E := fun z : ℝ => z^2*Real.exp (2*k*z)
    Integrable E ν ∧ (∫ z,E z ∂ν)≤R36_positiveMomentConst := by
  intro t r ν E
  by_cases hWidth : ((p+4:ℕ):ℝ)*θ^2≤4
  · have hV := R36_middle_tilt_predecessor_floor a θ N hN (p:=p) (by omega) ha0 ha hθ hθ1
      hCut hSkew hErr hWidth
    have hm : 0 < Real.exp (-5)*R36_middleTiltFloor :=
      mul_pos (Real.exp_pos _) R36_middleTiltFloor_pos
    have hr : 0 ≤ r := by unfold r; positivity [R41_saddleMean_positive a θ ha0 (by linarith : θ<1)]
    obtain ⟨hI,hB⟩ := R36_left_doob_quadratic_exp a μ c _ ha0 hμ hN t ht r hr hc k hk hm hV
    exact ⟨hI,hB.trans (le_max_left _ _)⟩
  · have hWidth' : 4≤((p+4:ℕ):ℝ)*θ^2 := le_of_lt (lt_of_not_ge hWidth)
    have hθpos : 0 < θ := by
      rcases eq_or_lt_of_le hθ with h | h
      · rw [← h] at hWidth
        simp at hWidth
      · exact h
    have hCast : ((p+3:ℕ):ℝ)≤((p+4:ℕ):ℝ) := by exact_mod_cast (show p+3≤p+4 by omega)
    have hCut' := hCut.trans hCast
    have hSkew' := hSkew.trans hCast
    have hErr' := hErr.trans (mul_le_mul_of_nonneg_left hCast (by positivity [Real.pi_pos,halfNormalFloor_pos]))
    let T := ((p+3:ℕ):ℝ)
    have hT : 0 < T := by unfold T; positivity
    have hTT : ((p+4:ℕ):ℝ) ≤ 2*T := by
      unfold T
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) p]
    have hW := hWidth'.trans (mul_le_mul_of_nonneg_right hTT (sq_nonneg θ))
    have hGate : 96*R41_payoffConst*changedActionMomentConst≤T*θ := by
      have hDense : 2≤T*θ^2 := by nlinarith only [hW]
      have L := mul_le_mul_of_nonneg_left hDense hT.le
      by_contra! hc
      have R := pow_lt_pow_left₀ hc (mul_nonneg hT.le hθ) (by decide : 2≠0)
      nlinarith only [L,R,hLarge]
    obtain ⟨hX,hInt⟩ := R41_Doob_weight_integrable a c θ hN hp ha0 ha hc hθpos hθ1
      hCut' hSkew' hErr' hWidth' hGate
    change Integrable (fun z : ℝ => Real.exp (z/4)) ν at hX
    change (∫ z,Real.exp (z/4) ∂ν)≤_ at hInt
    have hE (z : ℝ) : 0≤E z := by unfold E; positivity
    have hDom : ∀ᵐ z ∂ν, E z≤R41_doobMomentPolyConst*Real.exp (z/4) := by
      filter_upwards [R41_payoffDoob_nonneg_ae a c N t r hc] with z hz
      have hZ := R41_centered_pow_exp8 (y:=0) (by norm_num) hz 2 (by norm_num)
      simp only [zero_sub,abs_neg,abs_of_nonneg hz] at hZ
      have hK : Real.exp (2*k*z)≤Real.exp (z/8) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hk hz])
      unfold E
      refine (mul_le_mul hZ hK (Real.exp_nonneg _) (by positivity [R41_doobMomentPolyConst_pos])).trans_eq ?_
      rw [mul_assoc,← Real.exp_add,show z/8+z/8=z/4 by ring]
    have hM : Measurable E := by unfold E; fun_prop
    have hI : Integrable E ν := (hX.const_mul R41_doobMomentPolyConst).mono' hM.aestronglyMeasurable
      (hDom.mono fun z hz => by rwa [Real.norm_of_nonneg (hE z)])
    refine ⟨hI,?_⟩
    refine (integral_mono_ae hI (hX.const_mul R41_doobMomentPolyConst) hDom).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hInt R41_doobMomentPolyConst_pos.le).trans (le_max_right _ _)

#print axioms R36_positive_doob_quadratic_exp
end StrongMaximalEndpoint
