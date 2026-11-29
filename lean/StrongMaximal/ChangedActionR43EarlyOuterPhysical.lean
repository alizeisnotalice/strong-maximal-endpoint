import StrongMaximal.ChangedActionR43OuterSwitch

namespace StrongMaximalEndpoint
open Set
open scoped ENNReal

set_option maxHeartbeats 9500000 in
/-- Actual early-left outer barrier switch at the t^(2/3) cutoff. The small
matched displacement appears exactly as |b| ≤ C_out/(4 t^(1/3)). -/
theorem R43_early_outer_physical_switch (α : ℝ) (hα : 1≤α) :
    ∃ C_out : ℝ, 0<C_out ∧
    ∀ (a μ κ r : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 99≤n+15 → (n+16)^2≤N → 1≤a → a≤3/2 → μ=1+Real.exp (-μ) →
      0≤κ → 0 ≤ s (n+16) → (μ-actionMean a)/(N:ℝ)≤κ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let S := T^(1/3:ℝ)
      let ℓ := 2*a-actionMean a
      r≤T*actionMean a-C_out*S^2 → |actionMean a-a|≤C_out/(4*S) →
      R43_leftOuter μ N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  let C := 28*R41_densityConst 0/halfNormalFloor
  let P := actionP (3/2)/8
  let K := 1+8*C/P+400/P
  have hC : 0≤C := by unfold C R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hP : 0<P := by unfold P; positivity [actionP_pos (3/2)]
  have hK : 1≤K := by
    unfold K
    have h := div_nonneg (show 0≤8*C by positivity) hP.le
    have h' := div_nonneg (show (0:ℝ)≤400 by norm_num) hP.le
    linarith only [h,h']
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hPK : P*K=P+8*C+400 := by unfold K; field_simp [hP.ne'] <;> ring
  have hA : 400≤P*K^2 := by
    have h := mul_le_mul_of_nonneg_left hK (show 0≤P*K by positivity)
    nlinarith only [h,hPK,hC,hP.le]
  have hB : 8*C≤P*K^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hK 2
    have e := mul_le_mul_of_nonneg_left h (show 0≤P*K by positivity)
    nlinarith only [e,hPK,hP.le]
  refine ⟨K,hK₀,?_⟩
  intro a μ κ r s N n hN hn htN ha ha' hμ hκ hs hFloor hCut hSkew hErr t T S ℓ hr hb
  have ha₀ : 0≤a := zero_le_one.trans ha
  have hα₀ : 0≤α := zero_le_one.trans hα
  have hT₁ : 1≤T := by unfold T t; exact_mod_cast (show 1≤n+16 by omega)
  have hT : 0<T := zero_lt_one.trans_le hT₁
  have hT₄ : 4≤T := by unfold T t; exact_mod_cast (show 4≤n+16 by omega)
  have hS₁ : 1≤S := by unfold S; exact Real.one_le_rpow hT₁ (by norm_num)
  have hSp : 0<S := zero_lt_one.trans_le hS₁
  have hS₃ : S^3=T := by
    unfold S
    rw [← Real.rpow_mul_natCast hT.le]
    norm_num
  let m := actionMean a
  let y := r/T
  let gap := m-y
  have hR₁ : r≤T*m := by
    have h := mul_nonneg hK₀.le (sq_nonneg S)
    linarith only [hr,h]
  have hg : 0<gap := by
    have h := mul_pos hK₀ (sq_pos_of_pos hSp)
    have hy : y < m := (div_lt_iff₀ hT).2 (by nlinarith only [hr,h])
    exact sub_pos.mpr hy
  have hSg : K≤S*gap := by
    have h := mul_le_mul_of_nonneg_right hr hSp.le
    have e : S^3=T := hS₃
    have hf : y*T=r := by unfold y; field_simp [hT.ne']
    have hEq : (S*gap)*T=S*(T*m-r) := by unfold gap; rw [← hf]; ring
    apply (le_of_mul_le_mul_right _ hT)
    rw [hEq]
    have e₂ : K*S^2*S=K*T := by rw [← hS₃]; ring
    nlinarith only [h,e₂]
  have hM : |m-ℓ|≤gap/2 := by
    have hA₀ : m-ℓ=2*(actionMean a-a) := by unfold m ℓ; ring
    rw [hA₀,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)
    have h' : K/(4*S)≤gap/4 := by
      apply (div_le_iff₀ (by positivity : 0<4*S)).2
      nlinarith only [hSg]
    linarith only [h,mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ)≤2)]
  have hD : gap/2≤|y-ℓ| := by
    have A := (abs_le.mp hM).2
    have B := neg_le_abs (y-ℓ)
    unfold gap
    linarith only [A,B]
  have hP' : P≤α*(actionP a/8) := by
    have h := Real.exp_le_exp.mpr ha'
    have e : actionP (3/2)≤actionP a := by
      unfold actionP
      rw [← one_div,← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add le_rfl h)
    have he := mul_le_mul_of_nonneg_right hα (show 0≤actionP a/8 by positivity [actionP_pos a])
    exact (div_le_div_of_nonneg_right e (by norm_num)).trans (by simpa only [one_mul] using he)
  have hD₂ : gap^2/4≤(y-ℓ)^2 := by
    have h := pow_le_pow_left₀ (show 0≤gap/2 by positivity) hD 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hK₂ : K^2≤T*gap^2 := by
    have h := pow_le_pow_left₀ hK₀.le hSg 2
    have e := mul_le_mul_of_nonneg_right hS₁ (show 0≤(S*gap)^2 by positivity)
    rw [one_mul] at e
    refine (h.trans e).trans_eq ?_
    rw [← hS₃]; ring
  have hK₃ : K^3≤T*gap^3 := by
    have h := pow_le_pow_left₀ hK₀.le hSg 3
    rwa [mul_pow,hS₃] at h
  let Q := α*(actionP a/8)*T*(y-ℓ)^2
  have hQ : P*(T*gap^2)/4≤Q := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hP' hT.le) hD₂ (by positivity) (by positivity [actionP_pos a])
    exact (le_of_eq (by ring : P*(T*gap^2)/4=(P*T)*(gap^2/4))).trans h
  have hq₀ : 100≤Q := by
    nlinarith only [hQ,hA,mul_le_mul_of_nonneg_left hK₂ hP.le]
  have hq₁ : 2*C/gap≤Q := by
    apply (div_le_iff₀ hg).2
    have h := mul_le_mul_of_nonneg_right hQ hg.le
    nlinarith only [h,hB,mul_le_mul_of_nonneg_left hK₃ hP.le]
  have hTn : T^2≤(N:ℝ) := by unfold T t; exact_mod_cast htN
  have hm : m≤5/2 := by
    have h := mul_le_mul ha' (actionP_le_one a) (actionP_pos a).le (by norm_num : (0:ℝ)≤3/2)
    unfold m actionMean
    linarith only [h]
  have hrN : r≤(N:ℝ)-1 := by
    have h₄ := mul_le_mul_of_nonneg_right hT₄ hT.le
    nlinarith only [hTn,h₄,hT₁,hR₁,mul_le_mul_of_nonneg_left hm hT.le]
  have he : saddleMean a 0=m := by simp [saddleMean,tiltedActionP,actionMean,m]
  exact R43_early_outer_switch_of_quadratic a μ ℓ α κ r s N n hN hn ha ha' hμ hα₀ hκ hs hrN
    hFloor hCut hSkew hErr (by rw [he]; exact hg) (by rw [he]; exact max_le hq₀ hq₁)

#print axioms R43_early_outer_physical_switch
end StrongMaximalEndpoint
