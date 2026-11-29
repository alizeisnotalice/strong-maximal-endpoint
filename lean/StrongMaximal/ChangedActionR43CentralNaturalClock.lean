import StrongMaximal.ChangedActionR43CentralPhysicalClock
import StrongMaximal.ChangedActionR36TubeStateSaddle
import StrongMaximal.ChangedActionR36NaturalTube

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 23000000 in
/-- Central comparison on the natural physical space-time tube. No saddles,
smallness checks, or spatial derivative hypotheses are supplied by callers. -/
theorem R43_central_natural_bounded_clock (μ α A : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hα : 1<α) (hA : 0≤A) :
    ∃ Λ B δa : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ, 0≤Λ ∧ 0≤B ∧ 0<δa ∧
    Monotone s ∧ (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧
    (∀ t≥t₀, s (t+1)-s t=B*R36_logCubeSource t) ∧
    ∀ (a y : ℝ) (n N : ℕ),
      0<N → 16≤n → n+16≤N → t₀≤n+16 → 0≤a → a≤5/2 → |a-μ|≤δa →
      let t := n+16
      let T := (t:ℝ)
      let b := actionMean a-a
      let β := Real.sqrt ((1+Real.log T)/T)
      let r := ((t+1:ℕ):ℝ)*y
      let ℓ := 2*a-actionMean a
      let V := R36_correctedReal a ℓ α s N
      |y-actionMean a|≤A*β → |b|≤A*β →
      ∀ c≥0, (∫ z,V t (r-z) ∂incrementLaw c)≤V (t+1) r+Λ*(b^2/N) := by
  let Z := 2*(A+1)
  let W := 4*A+20
  let D := 2*W^2
  have hZ : 1≤Z := by unfold Z; linarith only [hA]
  have hZW : Z≤W := by unfold Z W; linarith only [hA]
  have hW : 1≤W := hZ.trans hZW
  have hD : 1≤D := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hW 2
    unfold D
    linarith only [h]
  obtain ⟨Λ,B,U,δa,s,T₀,hΛ,hB,hU,hδ,hMon,hBound,hClock,hStep⟩ := R43_central_physical_bounded_clock μ α 1 D hμ hα zero_le_one hD
  let U' := min U (1/10000)
  have hU' : 0<U' := by unfold U'; positivity
  obtain ⟨T₁,hSmall⟩ := eventually_atTop.mp (R36_natural_tube_eventual_smallness D U' hD hU')
  have htends : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR : 0<Real.pi*halfNormalFloor := by positivity [Real.pi_pos,halfNormalFloor_pos]
  have hBig : ∀ᶠ t : ℕ in atTop, (16:ℝ)^6≤(t:ℝ) ∧ (43:ℝ)^2≤(t:ℝ) ∧
      R41_zeroConst≤(Real.pi*halfNormalFloor)*(t:ℝ) ∧
      (96*R41_payoffConst*changedActionMomentConst)^2≤2*(t:ℝ) := by
    filter_upwards [htends.eventually_ge_atTop ((16:ℝ)^6),htends.eventually_ge_atTop ((43:ℝ)^2),
        htends.eventually_ge_atTop (R41_zeroConst/(Real.pi*halfNormalFloor)),
        htends.eventually_ge_atTop ((96*R41_payoffConst*changedActionMomentConst)^2/2)] with t h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,(div_le_iff₀ hR).1 h₃ |>.trans_eq (mul_comm _ _),
      (div_le_iff₀ (by norm_num : (0:ℝ)<2)).1 h₄ |>.trans_eq (mul_comm _ _)⟩
  have hLog : ∀ᶠ t : ℕ in atTop, 1≤Real.log (t:ℝ) :=
    (Real.tendsto_log_atTop.comp htends).eventually_ge_atTop 1
  obtain ⟨T₂,hGate⟩ := eventually_atTop.mp (hBig.and hLog)
  let t₀ := max 960 (max T₀ (max T₁ T₂))
  have hClock' : ∀ t≥t₀, s (t+1)-s t=B*R36_logCubeSource t := fun t ht =>
    hClock t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  refine ⟨Λ,B,δa,s,t₀,hΛ,hB,hδ,hMon,hBound,hClock',?_⟩
  intro a y n N hN hn htN ht₀ ha ha' haδ t T b β r ℓ V hy hb
  have ht : 960≤t := (le_max_left _ _).trans ht₀
  have hT₀ : T₀≤t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₀
  have hT₁ : T₁≤t := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht₀
  have hT₂ : T₂≤t := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht₀
  obtain ⟨⟨hCut,hSkew,hErr,hLarge⟩,hLog₁⟩ := hGate t hT₂
  have hT₉ : 960≤T := by unfold T; exact_mod_cast ht
  have hT : 0<T := by linarith only [hT₉]
  have hT' : 1≤T := by linarith only [hT₉]
  have hβ : 0<β := Real.sqrt_pos.mpr (div_pos (by linarith only [hLog₁]) hT)
  have hβ₂ : β^2=(1+Real.log T)/T := Real.sq_sqrt (by positivity : 0≤(1+Real.log T)/T)
  have hβgate : T*β^2=1+Real.log T := by
    rw [hβ₂]
    field_simp [hT.ne']
  have hτβ : 1≤Real.sqrt T*β := by
    have h := Real.sqrt_nonneg T
    have e : (Real.sqrt T*β)^2=1+Real.log T := by rw [mul_pow,Real.sq_sqrt hT.le,hβgate]
    nlinarith only [e,hLog₁,mul_nonneg h hβ.le]
  have hinv : 1/T≤β := by
    apply (div_le_iff₀ hT).2
    have hτ : 1≤Real.sqrt T := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT'
    have h := mul_le_mul_of_nonneg_right hτ (show 0≤Real.sqrt T*β by positivity)
    rw [one_mul,← mul_assoc,← pow_two, Real.sq_sqrt hT.le] at h
    nlinarith only [h,hτβ]
  let ζ := Z*β
  let ρ := W*β
  have hζ : 0<ζ := mul_pos (zero_lt_one.trans_le hZ) hβ
  have hζρ : ζ≤ρ := mul_le_mul_of_nonneg_right hZW hβ.le
  have hρ : 0≤ρ := hζ.le.trans hζρ
  have hτρ : 1≤Real.sqrt T*ρ := hτβ.trans (mul_le_mul_of_nonneg_left
    (by unfold ρ; simpa only [one_mul] using mul_le_mul_of_nonneg_right hW hβ.le) (Real.sqrt_nonneg _))
  have hLogρ : T*ρ^2≤D*Real.log T := by
    unfold ρ D
    rw [mul_pow,show T*(W^2*β^2)=W^2*(T*β^2) by ring,hβgate]
    nlinarith only [mul_le_mul_of_nonneg_left hLog₁ (sq_nonneg W)]
  have hu := hSmall t hT₁ ρ hρ hLogρ
  have hρu : ρ≤(Real.sqrt T)^2*ρ^3 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    rw [one_pow,mul_pow] at H
    nlinarith only [mul_le_mul_of_nonneg_right H hρ]
  have hρtiny : ρ≤1/10000 := hρu.trans (hu.trans (min_le_right _ _))
  have hy₁ : |y-actionMean a|≤ρ := hy.trans (mul_le_mul_of_nonneg_right
    (show A≤W by unfold W; linarith only [hA]) hβ.le)
  have hbase : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  have hy' : |y-saddleMean a 0|≤1/192 := by rw [hbase]; exact hy₁.trans (hρtiny.trans (by norm_num))
  have ha3 : a≤3 := ha'.trans (by norm_num)
  obtain ⟨θ,η,hyθ,hrη,hθe,hηe,hθh,hηh,hθη,hdisp⟩ := R36_tube_state_saddles a y t ht ha ha3 hy'
  rw [hbase] at hθe hηe
  have hθabs : |θ|≤ζ := by
    have H := mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤2)
    unfold ζ Z
    nlinarith only [hθe,H,hβ.le]
  have hηabs : |η|≤ρ := by
    have H := mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤2)
    have H' := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ)≤10)
    change (10:ℝ)*(1/T)≤10*β at H'
    rw [← div_eq_mul_one_div] at H'
    unfold ρ W
    nlinarith only [hηe,H,H',mul_nonneg hA hβ.le,hβ.le]
  have hθc : |θ|≤1/12 := hθh.trans (by norm_num)
  have hηc : |η|≤1/12 := hηh.trans (by norm_num)
  have hscale (q : ℝ) (hq : |q|≤1/12) : |(1-q)*a|≤3 := by
    have h := abs_le.mp hq
    rw [abs_mul,abs_of_nonneg (show 0≤1-q by linarith only [h.2]),abs_of_nonneg ha]
    have H := mul_le_mul (show 1-q≤13/12 by linarith only [h.1]) ha' ha (by norm_num : (0:ℝ)≤13/12)
    linarith only [H]
  have hb' : |b|≤ρ := hb.trans (mul_le_mul_of_nonneg_right (show A≤W by unfold W; linarith only [hA]) hβ.le)
  have hbase' : |saddleMean a 0-ℓ|≤1*ζ := by
    rw [hbase,show actionMean a-ℓ=2*b by unfold ℓ b; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),one_mul]
    have H := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)
    unfold ζ Z
    nlinarith only [H,hβ.le]
  have hδy : |y-ℓ|≤3*A*β := by
    have e : y-ℓ=(y-actionMean a)+2*b := by unfold ℓ b; ring
    rw [e]
    have hb₂ : |2*b|≤2*(A*β) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hy hb₂).trans_eq (by ring))
  have hdisp' : |saddleMean a η-ℓ|≤ρ := by
    have i := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ)≤5)
    rw [← div_eq_mul_one_div] at i
    unfold ρ W
    nlinarith only [hdisp ℓ,hδy,i,hβ.le,mul_nonneg hA hβ.le]
  have hζs : 2*ζ<1/12 := by linarith only [hζρ,hρtiny]
  have hlogζ : 1+Real.log T≤T*ζ^2 := by
    rw [← hβgate]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ.le
      (by unfold ζ; simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ hβ.le) 2) hT.le
  have h5 : 5≤T*ζ := by
    have hτ₅ : 5≤Real.sqrt T := by
      have e := Real.sqrt_le_sqrt (show (25:ℝ)≤T by linarith only [hT₉])
      simpa only [show Real.sqrt 25=5 by norm_num] using e
    have h := mul_le_mul_of_nonneg_right hτβ (Real.sqrt_nonneg T)
    rw [one_mul,show Real.sqrt T*β*Real.sqrt T=(Real.sqrt T)^2*β by ring,Real.sq_sqrt hT.le] at h
    exact (hτ₅.trans h).trans (mul_le_mul_of_nonneg_left
      (by unfold ζ; simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ hβ.le) hT.le)
  have he : r=((t+1:ℕ):ℝ)*saddleMean a θ := by unfold r; rw [hyθ]
  have H := hStep a θ η ζ ρ N n hN hn htN hT₀ ha ha3 haδ hθc hηh hθη ((le_abs_self θ).trans hθabs)
    (hscale θ hθc) (hscale η hηc) (hθabs.trans hζρ) hηabs hb' hdisp' hζ hζρ hζs hbase' hlogζ h5
    hCut hSkew hErr hLarge hτρ (hu.trans (min_le_left _ _)) hLogρ
    (by rw [← he]; exact hrη)
  rw [← he] at H
  exact H

#print axioms R43_central_natural_bounded_clock
end StrongMaximalEndpoint
