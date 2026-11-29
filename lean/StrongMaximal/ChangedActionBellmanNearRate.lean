import StrongMaximal.ChangedActionPhaseActualTransport

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

theorem R41_bridge_log_near (a c θ μ K₀ K : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (hθ : 0<θ) (hθ1 : θ≤1/12) (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c)
    (hμ : 0≤μ) (hroot : μ=1+Real.exp (-μ)) (hK₀ : 0≤K₀) (hK : 0≤K)
    (hNear : |a-μ|≤K₀*θ) (hChange : |c-a|≤K*θ)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let C := (2*(K₀+K+3)+15*changedActionMomentConst)*R41_payoffConst*K
    Real.log (((∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c)/
      referencePayoff a N (t+1) r).toReal) ≤
      Real.log (actionMGF c θ/actionMGF a θ).toReal + C*θ/(t:ℝ) := by
  intro t r C
  let J := ∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c
  let V := referencePayoff a N (t+1) r
  let M := (actionMGF c θ/actionMGF a θ).toReal
  have hη : θ<1 := by linarith
  have hM (d : ℝ) : 0<(actionMGF d θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos d θ hη).ne' (actionMGF_ne_top d θ hη)
  have hMp : 0<M := by unfold M; rw [ENNReal.toReal_div]; exact div_pos (hM c) (hM a)
  obtain ⟨hJ0,hJt⟩ := R41_payoff_kernel_finite_pos a c θ hN t r hθ hη
  obtain ⟨hV0,hVt⟩ := R41_referencePayoff_finite_pos a θ hN (t+1) r hθ hη
  have hPos : 0<(J/V).toReal := by rw [ENNReal.toReal_div]; exact div_pos (ENNReal.toReal_pos hJ0 hJt) (ENNReal.toReal_pos hV0 hVt)
  obtain ⟨e,he,heq⟩ := R41_equation10_actual a c θ μ K₀ K hN hp hθ hθ1 ha0 ha hc hμ hroot
    hK₀ hK hNear hChange hCut hSkew hErr hWidth
  change (J/V).toReal=M*(1+e) at heq
  rw [heq] at hPos
  have he1 : 0<1+e := pos_of_mul_pos_right hPos hMp.le
  change Real.log (J/V).toReal ≤ Real.log M+C*θ/(t:ℝ)
  rw [heq,Real.log_mul hMp.ne' he1.ne']
  have h := Real.log_le_sub_one_of_pos he1
  have h' := (le_abs_self e).trans he
  linarith only [h,h']

theorem R41_actual_source_log_rate (a ℓ α θ K : ℝ) (s : ℕ→ℝ) {N n : ℕ}
    (hN : 0<N) (hn : 8≤n) (ha0 : 0≤a) (ha : a≤3) (hα : 0≤α) (hK : 0≤K)
    (hθ : 0<θ) (hθ1 : θ≤1/12) (horizon : n+17≤N) (hs : Monotone s)
    (hCut : (16:ℝ)^6≤((n+17:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+17:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+17:ℕ):ℝ))
    (hWidth : 4≤((n+17:ℕ):ℝ)*θ^2) (hSmall : 2*R41_millsValueConst≤((n+17:ℕ):ℝ)*θ^2)
    (hMatch : |saddleMean a 0-ℓ|≤K*θ) :
    let t := n+16
    let y := saddleMean a θ
    let r := ((t+1:ℕ):ℝ)*y
    let D := actionP a/8*θ*(1-θ)*(y-ℓ)^2
    let C := α*(K+13)^2*(1+2*R41_millsValueConst)
    α*D-C*θ/(t:ℝ) ≤ R41_poissonSource a ℓ α s t r/(referencePayoff a N (t+1) r).toReal := by
  intro t y r D C
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hη : θ<1 := by linarith
  have hM := R41_saddleMean_window a 0 θ ha' le_rfl hθ.le hθ1
  have hD : |y-ℓ|≤(K+13)*θ := by
    rw [show y-ℓ=(y-saddleMean a 0)+(saddleMean a 0-ℓ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ y-saddleMean a 0 by unfold y; linarith only [hM.1,hθ])]
    unfold y
    nlinarith only [hM.2,hMatch]
  have hp : 9≤n+14 := by omega
  have he : n+14+3=n+17 := by omega
  have he' : n+14+2=n+16 := by omega
  have hp' : 0≤actionP a/8 := div_nonneg (actionP_pos a).le (by norm_num)
  have hγ := R41_poissonSource_lower ha0 ℓ α (t:=t) hs (by unfold t; omega) r
  have e : r/((t+1:ℕ):ℝ)=y := by unfold r; field_simp
  rw [e] at hγ
  have hF := R41_true_density_at_saddle a θ hη (k:=n+16) (by omega) (r:=r) (by rfl)
  have h := R41_equation15_actual_of_source a θ hN hp ha' hθ hθ1
    (by rwa [he]) (by rwa [he]) (by rwa [he]) (by rwa [he]) (by rwa [he]) (by rwa [he])
    (r:=r) (f:=R41_referenceDensity a (t+1) r)
    (by rw [he]) (by rw [he,he']; exact hF) hα hp' (by positivity) hD (by unfold t y at *; exact hγ)
  simp only [he] at h
  refine le_trans ?_ h
  have hMV : 0≤R41_millsValueConst := by
    unfold R41_millsValueConst R41_centerConst R41_densityConst
    positivity [halfNormalFloor_pos]
  have hT : 0<(t:ℝ) := by unfold t; positivity
  have hT' : (t:ℝ)≤((n+17:ℕ):ℝ) := by unfold t; exact_mod_cast (show n+16≤n+17 by omega)
  have hp1 : actionP a/8≤1 := by linarith [actionP_le_one a]
  have hC : α*(actionP a/8)*(K+13)^2*(1+2*R41_millsValueConst)≤C := by
    dsimp [C]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hα) (sq_nonneg (K+13))
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  have hCe : 0≤C*θ := by dsimp [C]; positivity
  have hL := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hθ.le) (by positivity : 0≤((n+17:ℕ):ℝ))).trans
    (div_le_div_of_nonneg_left hCe hT hT')
  change α*D-C*θ/(t:ℝ)≤_
  unfold D
  nlinarith only [hL]

#print axioms R41_bridge_log_near
#print axioms R41_actual_source_log_rate
end StrongMaximalEndpoint
