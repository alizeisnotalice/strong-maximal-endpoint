import StrongMaximal.ChangedActionLeftSource

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R41_referenceDensity_left_gaussian (a x : ℝ) (n : ℕ)
    (ha0 : 0 ≤ a) (ha : a ≤ 3) (hx : 0 ≤ x) (hn : 8 ≤ n) :
    R41_referenceDensity a (n+16) (((n+16:ℕ):ℝ)*saddleMean a 0-x) ≤
      (4*R41_densityConst 0/Real.sqrt ((n+16:ℕ):ℝ)) *
        Real.exp (-x^2/(96*((n+16:ℕ):ℝ))) := by
  have h := R41_referenceDensity_zero_centered a (((n+16:ℕ):ℝ)*saddleMean a 0-x) (n+13)
  simp only [show n+13+3=n+16 by omega,show n+13+2=n+15 by omega,
    show ∀ y : ℝ, y-x-y=-x by intro; ring] at h
  rw [h]
  simpa only [show n+16-1=n+15 by omega] using
    R41_centeredDensity_left_gaussian a x (n+16) ha0 ha hx (by omega)

theorem R41_gaussian_quadratic_gate (x T : ℝ) (hT : 0 < T) :
    x^2/T*Real.exp (-x^2/(96*T)) ≤ 96 := by
  let z := x^2/(96*T)
  have hz : 0 ≤ z := by unfold z; positivity
  have h := mul_le_mul_of_nonneg_right
    (show z ≤ Real.exp z by linarith [Real.add_one_le_exp z]) (Real.exp_pos (-z)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have e : x^2/T*Real.exp (-x^2/(96*T)) = 96*(z*Real.exp (-z)) := by
    unfold z
    rw [neg_div]
    ring
  rw [e]
  linarith

theorem R41_poisson_left_source_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ℓ r : ℝ) (n : ℕ),
      0 ≤ a → a ≤ 3 → 8 ≤ n → r ≤ ((n+16:ℕ):ℝ)*saddleMean a 0 →
      let T := ((n+16:ℕ):ℝ)
      0 ≤ R41_poisson a ℓ (n+16) r ∧
      R41_poisson a ℓ (n+16) r ≤ C*(1+T*(saddleMean a 0-ℓ)^2+Real.log T)/Real.sqrt T := by
  obtain ⟨D,hD,hB⟩ := R41_auxiliary_pair_sup
  let A := R41_densityConst 0
  have hA : 0 ≤ A := by unfold A R41_densityConst; positivity
  refine ⟨768*A+D,by positivity,?_⟩
  intro a ℓ r n ha0 ha hn hr T
  let m := saddleMean a 0
  let x := T*m-r
  let d := m-ℓ
  let E := Real.exp (-x^2/(96*T))
  let f := R41_referenceDensity a (n+16) r
  let g := R36_actualPairFullDensity a (n+13) r
  let H := R36_harmonic (n+16)-1
  have hT : 0 < T := by dsimp [T]; positivity
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by unfold T; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hDsq : 0 ≤ T*d^2 := by positivity
  have hf0 : 0 ≤ f := (R41_referenceDensity_bounds ha0 (n+16) r).1
  have hfe : f ≤ 4*A/Real.sqrt T*E := by
    have h := R41_referenceDensity_left_gaussian a x n ha0 ha hx hn
    change R41_referenceDensity a (n+16) (T*m-x) ≤ _ at h
    rw [show T*m-x=r by unfold x; ring] at h
    exact h
  have hg : g ≤ D/Real.sqrt T :=
    hB a r n (by rwa [abs_of_nonneg ha0]) (by omega)
  obtain ⟨hH,hHlog⟩ := R41_R36_harmonic_bounds (n+16) (by omega)
  have hP : 0 ≤ actionP a/8 := by positivity [actionP_pos a]
  have hP1 : actionP a/8 ≤ 1 := by linarith [actionP_le_one a]
  have hquad : E*(T*(r/T-ℓ)^2) ≤ 2*(96+T*d^2) := by
    have hbase : T*(r/T-ℓ)^2 ≤ 2*(x^2/T+T*d^2) := by
      rw [show r/T-ℓ=d-x/T by unfold d x; field_simp; ring]
      have h1 : (d-x/T)^2 ≤ 2*(d^2+(x/T)^2) := by nlinarith only [sq_nonneg (d+x/T)]
      refine (mul_le_mul_of_nonneg_left h1 hT.le).trans_eq ?_
      field_simp
      <;> ring
    have h1 := mul_le_mul_of_nonneg_left hbase hE
    have h2 := R41_gaussian_quadratic_gate x T hT
    have h3 := mul_le_mul_of_nonneg_right hE1 hDsq
    nlinarith only [h1,h2,h3]
  have hSrc : T*(f*(r/T-ℓ)^2) ≤ (8*A/Real.sqrt T)*(96+T*d^2) := by
    have h := mul_le_mul_of_nonneg_right hfe (show 0 ≤ T*(r/T-ℓ)^2 by positivity)
    have h' := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 4*A/Real.sqrt T by positivity)
    calc
      _ = f*(T*(r/T-ℓ)^2) := by ring
      _ ≤ _ := h
      _ = (4*A/Real.sqrt T)*(E*(T*(r/T-ℓ)^2)) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  have hHr : g*H ≤ (D/Real.sqrt T)*Real.log T :=
    (mul_le_mul_of_nonneg_right hg hH).trans (mul_le_mul_of_nonneg_left hHlog (by positivity))
  refine ⟨(R41_poisson_bounds ha0 ℓ (n+16) r).1,?_⟩
  have he := R36_poisson_closed_pointwise ha0 ℓ (n+13) r
  simp only [show n+13+3=n+16 by omega] at he
  rw [he]
  unfold R36_closedPoisson
  change (actionP a/8)*(T*(f*(r/T-ℓ)^2)+g*H) ≤ _
  have hU := add_le_add hSrc hHr
  have hU0 : 0 ≤ (8*A/Real.sqrt T)*(96+T*d^2)+(D/Real.sqrt T)*Real.log T := by positivity
  refine ((mul_le_mul_of_nonneg_left hU hP).trans
    (mul_le_of_le_one_left hU0 hP1)).trans ?_
  apply (le_div_iff₀ hs).mpr
  have hE' : ((8*A/Real.sqrt T)*(96+T*d^2)+(D/Real.sqrt T)*Real.log T)*Real.sqrt T =
      8*A*(96+T*d^2)+D*Real.log T := by field_simp
  rw [hE']
  change 8*A*(96+T*d^2)+D*Real.log T ≤ (768*A+D)*(1+T*d^2+Real.log T)
  nlinarith only [hD,mul_nonneg hA hDsq,mul_nonneg hA hlog,mul_nonneg hD hDsq]

#print axioms R41_poisson_left_source_bound
end StrongMaximalEndpoint
