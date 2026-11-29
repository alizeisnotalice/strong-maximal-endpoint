import StrongMaximal.ChangedActionR44BudgetFinite
import StrongMaximal.ChangedActionR44BudgetGates
import StrongMaximal.ChangedActionR44StrictDeficit

namespace StrongMaximalEndpoint
open Filter
open scoped ENNReal Topology

theorem R44_historyR_le_exp_of_rejection (N : ℕ) (s : ℝ)
    (H : ∀ (h : ℝ→ℝ), Monotone h → (∀ t ≥ 0, 0 ≤ h t) →
      ∀ P : List PredictableRankAction, P.length=N →
      expBudget (profileModular N h) ≤ ENNReal.ofReal (Real.exp (-s)) →
      historyFeedbackValue (fun z => ENNReal.ofReal (h z)) P 0 (fun _ => (0,0)) ≤ 1) :
    historyR N  ≤  ENNReal.ofReal (Real.exp s) := by
  unfold historyR
  refine iSup_le fun h => iSup_le fun hm => iSup_le fun hp => iSup_le fun _hb =>
    iSup_le fun P => iSup_le fun hP => iSup_le fun hs => ?_
  have J : ENNReal.ofReal (Real.exp (-s))  ≤  expBudget (profileModular N h) :=
    le_of_lt (lt_of_not_ge (fun hbud => (not_lt_of_ge (H h hm hp P hP hbud)) hs))
  rw [one_div]
  refine (ENNReal.inv_le_inv.mpr J).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg,neg_neg]

theorem R44_log_square_over_horizon_zero :
    Tendsto (fun N : ℕ => (Real.log (N:ℝ))^2/(N:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun N : ℕ => Real.log (N:ℝ)/Real.sqrt (N:ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul] using (R44_gaussian_logarithmic_scales 1 zero_lt_one).1
  have J := H.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at J
  apply J.congr'
  exact Eventually.of_forall (fun N => by
    change (Real.log (N:ℝ)/Real.sqrt (N:ℝ))^2=(Real.log (N:ℝ))^2/(N:ℝ)
    rw [div_pow,Real.sq_sqrt (by positivity)])

set_option maxHeartbeats 8500000 in
/-- Original R44 sharp-order upper estimate, now for the actual Orlicz
history model and the original strong maximal endpoint constant. -/
theorem R44_endpoint_upper_at_every_larger_coefficient (μ C : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hC : (3+μ)/12 < C) :
    ∀ᶠ N : ℕ in atTop,
      historyR N  ≤  ENNReal.ofReal (Real.exp (R44_paperThreshold μ C N)) ∧
      endpointConst N  ≤  ENNReal.ofReal (Real.exp (R44_paperThreshold μ C N)) := by
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  let g := (μ-1)/8
  let δ := C-(3+μ)/12
  have hg : 0<g := by unfold g; linarith only [hμ,Real.exp_pos (-μ)]
  have hδ : 0<δ := sub_pos.mpr hC
  let α := 1+δ/(2*g)
  have hα : 1<α := by unfold α; linarith only [div_pos hδ (by positivity : 0<2*g)]
  have hC' : (9-μ)/24+α*((μ-1)/8)<C := by
    have e : α*g=g+δ/2 := by unfold α; field_simp [hg.ne'] <;> ring
    change (9-μ)/24+α*g<C
    rw [e]
    unfold δ g
    linarith only [hC]
  obtain ⟨κ,hκ,H_deficit⟩ := R44_strict_adaptive_terminal_deficit μ α C hμ hα hC'
  obtain ⟨k,hk,H_gates⟩ := R44_budget_threshold_gates μ C hm
  let K := 4*(4*Real.exp 18+2*k)+2
  have hK : 0 ≤ K := by unfold K; positivity
  have hLog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H_small₀ := R44_log_square_over_horizon_zero.const_mul κ
  rw [mul_zero] at H_small₀
  have H_small := H_small₀.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hDef : ∀ᶠ N : ℕ in atTop,
      adaptiveU N (R44_paperThreshold μ C N) ≤ ENNReal.ofReal (1-κ*(Real.log (N:ℝ))^2/(N:ℝ)) := by
    obtain ⟨n₀,H⟩ := eventually_atTop.mp H_deficit
    refine eventually_atTop.2 ⟨n₀+18,fun N hN => ?_⟩
    have he : (N-18)+18=N := by omega
    have J := H (N-18) (by omega)
    simp only [he] at J
    exact J
  filter_upwards [hDef,H_gates,hLog.eventually_ge_atTop (K/κ),H_small] with N hD hG hL hSmall
  let T : ℝ := (N:ℝ)
  let L : ℝ := Real.log T
  let W : ℝ := Real.sqrt T
  let s : ℝ := R44_paperThreshold μ C N
  let y := s+W*L
  let θ := 32/T
  let η := L/(288*W)
  let E := 4/T^2*(4*T*Real.exp 18+2*(max (T*μ-s) 0)^2)
  let d := κ*L^2/T
  obtain ⟨hN,hL₁,hs,hy,hη,hθη,hwin,hNear,hFar⟩ := hG
  have hTP : 0<T := by unfold T; exact_mod_cast (show 0<N by omega)
  have hT₁ : 1 ≤ T := by unfold T; exact_mod_cast (show 1 ≤ N by omega)
  have hLP : 0<L := zero_lt_one.trans_le hL₁
  have hd : d ≤ 1 := by
    change κ*(L^2/T)<1 at hSmall
    unfold d
    rw [mul_div_assoc]
    exact hSmall.le
  have eExp : Real.exp (-(2*L))=1/T^2 := by
    rw [Real.exp_neg,show 2*L=L+L by ring,Real.exp_add]
    unfold L
    rw [Real.exp_log hTP,pow_two,one_div]
  have hsF : Real.exp (-s) ≤ 1/T^2 := by
    rw [← eExp]
    exact Real.exp_le_exp.mpr (by linarith only [hs])
  have hFarF : Real.exp (-η*y+T*(μ*(θ+η)+18*(θ+η)^2)) ≤ 1/T^2 := by
    rw [← eExp]
    exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using hFar)
  have hE : E  ≤  (K-2)*L/T := by
    have B := mul_le_mul_of_nonneg_left hNear (by norm_num : (0:ℝ) ≤ 2)
    have H₁ : 1 ≤ L := hL₁
    have C := mul_le_mul_of_nonneg_left H₁ (show 0 ≤ 4*T*Real.exp 18 by positivity)
    have B' : 4*T*Real.exp 18+2*(max (T*μ-s) 0)^2  ≤  4*T*Real.exp 18*L+2*(k*T*L) := by
      have A : 4*T*Real.exp 18 ≤ 4*T*Real.exp 18*L := by
        simpa only [mul_one] using C
      exact add_le_add A B
    unfold E
    refine (mul_le_mul_of_nonneg_left B' (by positivity)).trans_eq ?_
    unfold K
    field_simp [hTP.ne']
    <;> ring
  have hGap : E+Real.exp (-s)+Real.exp (-η*y+T*(μ*(θ+η)+18*(θ+η)^2)) ≤ d := by
    have B : 1/T^2 ≤ L/T := by
      have h := mul_le_mul_of_nonneg_right hT₁ hLP.le
      have hTL : 1 ≤ T*L := by nlinarith only [h,hL₁]
      apply (div_le_iff₀ (by positivity : 0<T^2)).2
      have e : L/T*T^2=L*T := by field_simp [hTP.ne'] <;> ring
      rw [e,mul_comm]
      exact hTL
    have C := (div_le_iff₀ hκ).1 (show K/κ ≤ L from hL)
    have D : K*L/T ≤ d := by
      have H := mul_le_mul_of_nonneg_right C hLP.le
      exact (div_le_div_of_nonneg_right H hTP.le).trans_eq (by unfold d; ring)
    exact (add_le_add (add_le_add hE (hsF.trans B)) (hFarF.trans B)).trans
      ((show (K-2)*L/T+L/T+L/T=K*L/T by ring).le.trans D)
  have hRej : ∀ (h : ℝ→ℝ), Monotone h → (∀ t ≥ 0, 0 ≤ h t) →
      ∀ P : List PredictableRankAction, P.length=N →
      expBudget (profileModular N h) ≤ ENNReal.ofReal (Real.exp (-s)) →
      historyFeedbackValue (fun z => ENNReal.ofReal (h z)) P 0 (fun _ => (0,0)) ≤ 1 := by
    intro h hmono hpos P hP hBud
    let m := N-1
    have hm3 : 3 ≤ m := by unfold m; omega
    have em : m+1=N := by unfold m; omega
    have H := R44_budget_to_actual_adaptive_payoff μ s y η hμ hy hη m hm3
      (by rw [em]; exact hθη) (by rw [em]; exact hwin) h hmono hpos (by rwa [em]) P (by rwa [em])
    simp only [em] at H
    change _ ≤ adaptiveU N s+ENNReal.ofReal E+ENNReal.ofReal (Real.exp (-s))+
      ENNReal.ofReal (Real.exp (-η*y+T*(μ*(θ+η)+18*(θ+η)^2))) at H
    refine H.trans ?_
    have hReal := add_le_add (add_le_add (add_le_add hD (le_rfl : ENNReal.ofReal E ≤ _))
      (le_rfl : ENNReal.ofReal (Real.exp (-s)) ≤ _))
      (le_rfl : ENNReal.ofReal (Real.exp (-η*y+T*(μ*(θ+η)+18*(θ+η)^2))) ≤ _)
    refine hReal.trans ?_
    change ENNReal.ofReal (1-d)+ENNReal.ofReal E+ENNReal.ofReal (Real.exp (-s))+
      ENNReal.ofReal (Real.exp (-η*y+T*(μ*(θ+η)+18*(θ+η)^2)))  ≤  1
    have hE₀ : 0 ≤ E := by unfold E; positivity
    have hS₀ : 0 ≤ 1-d := sub_nonneg.mpr hd
    rw [← ENNReal.ofReal_add hS₀ hE₀,← ENNReal.ofReal_add (add_nonneg hS₀ hE₀) (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hS₀ hE₀) (Real.exp_nonneg _)) (Real.exp_nonneg _),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hGap])
  have hr := R44_historyR_le_exp_of_rejection N s hRej
  exact ⟨hr,((strong_maximal_endpoint_bridge N (by omega)).2).trans hr⟩

#print axioms R44_endpoint_upper_at_every_larger_coefficient
end StrongMaximalEndpoint
