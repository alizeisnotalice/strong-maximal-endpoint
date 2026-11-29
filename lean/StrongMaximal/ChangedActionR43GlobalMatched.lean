import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StrongMaximal.ChangedActionR43AssemblyEndpoints
import StrongMaximal.ChangedActionR43LateLeftComplete
import StrongMaximal.ChangedActionR43EarlyOuterPhysical

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology ENNReal

set_option maxHeartbeats 9000000 in
/-- Whole-state finite supersolution with one common bounded clock.
The remaining matching assumptions are on the endpoint parameter,
not on the state, branches, or any numerical approximation. -/
theorem R43_global_finite_matched_assembly
    (μ α Sb ζ Λmin : ℝ) (hμ : μ=1+Real.exp (-μ)) (hα : 1<α) (hSb : 0 ≤ Sb) (hζ : 0<ζ) :
    ∃ Λ ρ δ : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ,
      0 ≤ Λ ∧ Λmin≤Λ ∧ 0<ρ ∧ ρ≤1/10000 ∧ 0<δ ∧ Monotone s ∧ (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧
      ∀ (a : ℝ) (N : ℕ),
        let b := actionMean a-a
        let ℓ := matchedEll a
        let κ := Λ*b^2/(N:ℝ)
        t₀ ≤ N → 1 ≤ a → a ≤ μ → |a-μ| ≤ δ → 0 ≤ b → |a-μ| ≤ 2*b →
        b^2 ≤ Sb*Real.log (N:ℝ)/(N:ℝ) →
        ζ*Real.log (N:ℝ)/(N:ℝ) ≤ Λ*b^2-(μ-actionMean a) →
        ∀ r, adaptiveU N r ≤
          gluedSupersolution (fun k => Iic ((k:ℝ)*saddleMean μ (2*ρ))) (R43_outer μ N)
            (R43_innerPayoff a ℓ α κ s N) N (r-4*(t₀:ℝ)) := by
  have hα₀ : 0≤α := by linarith only [hα]
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₀ : 0≤μ := by linarith only [hμ₁]
  have hμ₂ : μ ≤ 3/2 := by
    have hE : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have hE' : Real.exp (-1) ≤ 1/2 := by rw [Real.exp_neg,one_div]; exact inv_anti₀ (by norm_num) hE
    have H := (Real.exp_le_exp.mpr (show -μ ≤ -1 by linarith only [hμ₁])).trans hE'
    linarith only [H,hμ]
  obtain ⟨E,R,hE,hR,Hright⟩ := R43_right_band_rank_action_uniform_floor α 1 1 hα (by norm_num) (by norm_num)
  let cap := min (E/100) (1/10000)
  have hcap : 0<cap := by unfold cap; positivity
  obtain ⟨ρ,AI,BI,hρ,hρcap,hρbig,hAI,hBI,Hif⟩ := R43_fixed_slope_interface_with_cap α cap hα hcap
  have hρE : 100*ρ ≤ E := by
    have H := hρcap.trans (min_le_left _ _ : cap ≤ E/100)
    linarith only [H]
  have hρtiny : ρ ≤ 1/10000 := hρcap.trans (min_le_right _ _)
  obtain ⟨C,hC,Houter⟩ := R43_early_outer_physical_switch α hα.le
  let A := max 60 (max (10*Real.sqrt R) (20*Real.sqrt Sb))
  have hA : 0≤A := (by norm_num : (0:ℝ)≤60).trans (le_max_left _ _)
  have hA₀ : 60 ≤ A := le_max_left _ _
  have hA₁ : 10*Real.sqrt R ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₂ : 20*Real.sqrt Sb ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Λc,B,δa,s,tc,hΛc,hB,hδa,hMon,hs,hClock,Hcentral⟩ := R43_central_natural_bounded_clock μ α A hμ hα hA
  let Λ := max Λc Λmin
  have hΛ : 0 ≤ Λ := hΛc.trans (le_max_left _ _)
  let δ := min δa (ρ/10)
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨TL,hTL,Hleft⟩ := R43_early_left_rank_band_matched μ α Λ (2*C) Sb 1 B hμ hα hΛ
    (by positivity) hSb (by norm_num) hB
  obtain ⟨TC,hTC,HC⟩ := R43_early_outer_cut_eventually C Sb hC hSb
  let x := fun t : ℕ => ((t+1:ℕ):ℝ)
  have htend : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop := htend.comp (tendsto_add_atTop_nat 1)
  have hpw : Tendsto (fun t : ℕ => (x t)^((1:ℝ)/24)) atTop atTop := (tendsto_rpow_atTop (show (0:ℝ)<1/24 by norm_num)).comp hxt
  have hxlog : ∀ᶠ t : ℕ in atTop, BI*(1+Real.log (x t)) ≤ x t := by
    filter_upwards [hxt.eventually_ge_atTop 1,
      hpw.eventually_ge_atTop (25*BI)] with t ht hw
    let w := (x t)^((1:ℝ)/24)
    have hw₁ : 1 ≤ w := Real.one_le_rpow ht (by norm_num)
    have hwT : w^24=x t := by
      unfold w
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),show (1:ℝ)/24*(24:ℕ)=1 by norm_num,Real.rpow_one]
    have H := Real.log_le_rpow_div (show 0≤x t by positivity) (show (0:ℝ)<1/24 by norm_num)
    change Real.log (x t) ≤ w/(1/24) at H
    change 25*BI ≤ w at hw
    have J := mul_le_mul_of_nonneg_left (show 1+Real.log (x t) ≤ 25*w by linarith only [H,hw₁]) hBI.le
    have K := mul_le_mul_of_nonneg_right hw (show 0 ≤ w by positivity)
    have K' : w^2 ≤ x t := by rw [← hwT]; exact pow_le_pow_right₀ hw₁ (by decide)
    nlinarith only [J,K,K']
  have gates : ∀ᶠ t : ℕ in atTop, tc ≤ t ∧ 128 ≤ t ∧
      (16:ℝ)^6 ≤ (t:ℝ) ∧ (43:ℝ)^2 ≤ (t:ℝ) ∧
      R41_zeroConst/(Real.pi*halfNormalFloor) ≤ (t:ℝ) ∧ R43_lateFloorConstant/ζ ≤ (t:ℝ) ∧
      Real.exp 1 ≤ (t:ℝ) ∧ 10/ρ ≤ (t:ℝ) ∧ TL ≤ (t:ℝ) ∧ TC ≤ (t:ℝ) ∧
      AI ≤ x t ∧ BI*(1+Real.log (x t)) ≤ x t := by
    filter_upwards [eventually_ge_atTop tc,eventually_ge_atTop (128:ℕ),htend.eventually_ge_atTop ((16:ℝ)^6),
      htend.eventually_ge_atTop ((43:ℝ)^2),htend.eventually_ge_atTop (R41_zeroConst/(Real.pi*halfNormalFloor)),
      htend.eventually_ge_atTop (R43_lateFloorConstant/ζ),htend.eventually_ge_atTop (Real.exp 1),
      htend.eventually_ge_atTop (10/ρ),htend.eventually_ge_atTop TL,htend.eventually_ge_atTop TC,
      hxt.eventually_ge_atTop AI,hxlog] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩
  obtain ⟨t₀,HG⟩ := eventually_atTop.mp gates
  refine ⟨Λ,ρ,δ,s,t₀,hΛ,le_max_right _ _,hρ,hρtiny,hδ,hMon,hs,?_⟩
  intro a N b ℓ κ ht₀ ha₁ haμ haδ hb ha2b hDrift hFloor
  have ha : 0≤a := zero_le_one.trans ha₁
  have ha₂ : a≤2 := haμ.trans (hμ₂.trans (by norm_num))
  have haClose : |a-μ|≤ρ/10 := haδ.trans (min_le_right _ _)
  have hN : 0<N := by obtain ⟨_,h,_⟩ := HG t₀ le_rfl; omega
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast hN
  have hκ : 0≤κ := by unfold κ; positivity
  let left := saddleMean μ ρ
  let right := saddleMean μ (2*ρ)
  have hcutSlope (t : ℕ) (h₀ : t₀≤t) (_ : t<N) : ((t+1:ℕ):ℝ)*left ≤ (t:ℝ)*right := by
    have H := R43_fixed_cut_slope_compatible μ ρ (t:ℝ) hμ hρ hρbig (HG t h₀).2.2.2.2.2.2.2.1
    simpa only [Nat.cast_succ] using H
  have hInterface (t : ℕ) (h₀ : t₀≤t) (hN' : t<N) (r : ℝ)
      (hl : ((t+1:ℕ):ℝ)*left≤r) (hr : r≤((t+1:ℕ):ℝ)*right) :
      R43_outer μ N (t+1) r ≤ R43_innerPayoff a ℓ α κ s N (t+1) r := by
    obtain ⟨_,h128,_,_,_,_,_,_,_,_,hAI,hBI⟩ := HG t h₀
    let n := t-2
    have en : n+3=t+1 := by unfold n; omega
    have H := Hif a μ κ r s N n hμ ha haμ haClose (by rw [en]; exact (hs _).1)
      hN (by unfold n; omega) (by rw [en]; omega)
      (by simpa only [en,x] using hAI) (by simpa only [en,x] using hBI)
      (by simpa only [en,left] using hl) (by simpa only [en,right] using hr)
    rw [en] at H
    exact (min_le_right _ _).trans H
  apply R43_actual_finite_assembly a ℓ α κ μ left right s N t₀ ha hμ hα₀ (hs _).1 ht₀ hcutSlope hInterface
  intro t h₀ hN' r p hp hp' hCut hActive
  obtain ⟨htc,h128,hCut₀,hSkew,hErr₀,hNsize,hExp,_,hTL',hTC',_,_⟩ := HG t h₀
  let n := t-16
  have en : n+16=t := by unfold n; omega
  have en' : n+17=t+1 := by omega
  have en'' : n+1+16=t+1 := by omega
  let T := (t:ℝ)
  let T' := ((t+1:ℕ):ℝ)
  let y := r/T'
  let β := Real.sqrt ((1+Real.log T)/T)
  have hTp : 0<T := by unfold T; positivity
  have hT'p : 0<T' := by unfold T'; positivity
  have ht2 : 2≤T := by unfold T; exact_mod_cast (show 2≤t by omega)
  have hT : 1≤T := by linarith only [ht2]
  have hT' : T'=T+1 := by unfold T T'; push_cast; rfl
  have hTLe : T≤T' := by rw [hT']; linarith
  have hTe : T≤(N:ℝ) := by unfold T; exact_mod_cast hN'.le
  have hry : T'*y=r := by unfold y; field_simp [hT'p.ne']
  have hBsc : |b|≤Real.sqrt Sb*β := R43_global_matched_drift_natural_scale b Sb T N hSb hExp hTe hDrift
  have hComplete : |b|≤A*β := by
    have H := mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ β by unfold β; positivity [Real.log_nonneg hT])
    nlinarith only [H,hBsc,show 0≤Real.sqrt Sb*β by positivity]
  have hβ : 0<β := Real.sqrt_pos.2 (by positivity [Real.log_nonneg hT])
  have hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*T := by
    have H := (div_le_iff₀ (show 0<Real.pi*halfNormalFloor by positivity [Real.pi_pos,halfNormalFloor_pos])).1 hErr₀
    change R41_zeroConst ≤ T*(Real.pi*halfNormalFloor) at H
    simpa only [mul_comm T] using H
  let I := R43_innerPayoff a ℓ α κ s N
  let O := R43_outer μ N
  have hMono : residualKernel p (fun x => min (O t x) (I t x)) r≤residualKernel p (I t) r :=
    residualKernel_mono p r (fun _ => min_le_right _ _)
  by_cases hCentral : |y-actionMean a|≤A*β
  · have H := Hcentral a y n N hN (by unfold n; omega) (by rw [en]; omega)
      (by simpa only [en] using htc) ha (by linarith only [ha₂]) (haδ.trans (min_le_left _ _))
      (by simpa only [en] using hCentral) (by simpa only [en] using hComplete)
    have hC : ∀ c≥0, (∫ z,R36_correctedReal a ℓ α s N t (r-z) ∂incrementLaw c) ≤
        R36_correctedReal a ℓ α s N (t+1) r+κ := by
      intro c hc
      have h := H c hc
      change (∫ z,R36_correctedReal a ℓ α s N (n+16)
        ((((n+16)+1:ℕ):ℝ)*y-z) ∂incrementLaw c) ≤
          R36_correctedReal a ℓ α s N ((n+16)+1) ((((n+16)+1:ℕ):ℝ)*y)+Λc*(b^2/(N:ℝ)) at h
      rw [en,hry] at h
      have hκcmp : Λc*(b^2/(N:ℝ))≤κ := by
        have Hκ := mul_le_mul_of_nonneg_right (show Λc≤Λ from le_max_left _ _)
          (show 0≤b^2/(N:ℝ) by positivity)
        unfold κ
        rw [mul_div_assoc]
        exact Hκ
      exact h.trans (add_le_add (le_rfl : R36_correctedReal a ℓ α s N (t+1) r≤
        R36_correctedReal a ℓ α s N (t+1) r) hκcmp)
    exact hMono.trans (R43_central_real_step_to_rank a μ ℓ α κ r p s N t hN (by omega)
      ha hμ hκ hp hp' hC)
  · have hDiff := lt_of_not_ge hCentral
    by_cases hLeft : y < actionMean a
    · have hLower : A*β ≤ actionMean a-y := by rw [abs_of_neg (sub_neg.mpr hLeft),neg_sub] at hDiff; exact hDiff.le
      by_cases hEarly : (t+1)^2≤N
      · let Z := T'^((1:ℝ)/3)
        have hZ : 0<Z := by unfold Z; positivity
        have hZ₃ : Z^3=T' := by
          unfold Z
          rw [← Real.rpow_natCast,← Real.rpow_mul hT'p.le,show (1:ℝ)/3*(3:ℕ)=1 by norm_num,Real.rpow_one]
        have hOut := HC T hTC'
        have hDriftOut : |b|≤C/(4*Z) := hBsc.trans (by unfold Z; rw [hT']; exact hOut.2)
        by_cases hOuter : r≤T'*actionMean a-C*Z^2
        · have hFloor' : (μ-actionMean a)/(N:ℝ)≤κ := by
            have H : 0≤ζ*Real.log (N:ℝ)/(N:ℝ) := by
              have HH := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)
              positivity
            exact div_le_div_of_nonneg_right (by linarith only [H,hFloor]) hN₀.le
          have Hj := Houter a μ κ r s N (n+1) hN (by unfold n; omega)
            (by rw [en'']; exact hEarly) ha₁ (haμ.trans hμ₂) hμ hκ (by simpa only [en''] using (hs (t+1)).1)
            hFloor' (by simpa only [en''] using hCut₀.trans hTLe)
            (by simpa only [en''] using hSkew.trans hTLe)
            (by simpa only [en''] using (hErr.trans
              (mul_le_mul_of_nonneg_left hTLe (by positivity [halfNormalFloor_pos,Real.pi_pos]))))
          simp only [en''] at Hj
          exact (not_le_of_gt hActive ((min_le_left _ _).trans (Hj hOuter hDriftOut))).elim
        · have hUpper : actionMean a-y≤C/Z := by
            have H := (lt_of_not_ge hOuter).le
            rw [← hry] at H
            apply (le_div_iff₀ hZ).2
            apply (le_of_mul_le_mul_right · (show 0<Z^2 by positivity))
            have E := (show (actionMean a-y)*Z*Z^2=T'*(actionMean a-y) by rw [← hZ₃]; ring)
            rw [E]
            nlinarith only [H]
          obtain ⟨q,hq,_,hy,hLo,hHi⟩ := R43_early_left_spatial_overlap a y T A C ha ha₂ hT hA₀ hC.le
            hLeft hOut.1 hLower (by rw [← hT']; exact hUpper)
          have hrr : r=T'*saddleMean a (-q) := by rw [← hy,hry]
          have hStepClock : |s (n+16)-s (n+16+1)| ≤
              B*(Real.log ((n+16:ℕ):ℝ))^6/(Real.sqrt ((n+16:ℕ):ℝ))^3 := by
            have inc := hClock (n+16) (by rw [en]; exact htc)
            have hmon : s (n+16) ≤ s (n+16+1) := hMon (Nat.le_succ _)
            rw [abs_of_nonpos (sub_nonpos.mpr hmon),neg_sub,inc,R43_clock_power_denominator (n+16),
              mul_div_assoc]
          have hC := Hleft a q p N n s (by simpa only [en] using hTL')
            (by rw [en]; exact_mod_cast ((Nat.pow_le_pow_left (show t≤t+1 by omega) 2).trans hEarly)) ha haμ hq
            (by simpa only [en] using hLo) (by simpa only [en] using hHi) hb hDrift
            (by linarith only [hFloor,show 0≤ζ*Real.log (N:ℝ)/(N:ℝ) by positivity [Real.log_nonneg (show (1:ℝ)≤(N:ℝ) by exact_mod_cast (show 1≤N by omega))]])
            (hs _).1 (hMon (Nat.le_succ _)) (hs _).2
            hStepClock hp hp'
          have hℓeq : actionMean a-2*(actionMean a-a)=ℓ := by unfold ℓ matchedEll; ring
          simp only [en,hℓeq] at hC
          simpa only [← hrr,T',I,O,κ,b] using hC
      · have HN : (N:ℝ)≤(T+1)^2 := by
          rw [← hT']
          unfold T'
          exact_mod_cast (le_of_lt (lt_of_not_ge hEarly))
        have ⟨hCube,hDev⟩ := R43_late_left_tube_overlap T N A (actionMean a-y) ht2 hN₀ HN hA₀ hLower
        rw [← hT'] at hCube hDev
        have hDev' : 72*T'*Real.log (N:ℝ)≤(T'*actionMean a-r)^2 := by
          rwa [show T'*(actionMean a-y)=T'*actionMean a-r by rw [mul_sub,hry]] at hDev
        have hLg : 1≤Real.log (N:ℝ) := by
          have H := Real.log_le_log (Real.exp_pos 1) (hExp.trans hTe)
          rwa [Real.log_exp] at H
        have hNsize' : R43_lateFloorConstant≤ζ*(N:ℝ) :=
          ((div_le_iff₀ hζ).1 hNsize).trans (by
            have H := mul_le_mul_of_nonneg_left hTe hζ.le
            nlinarith only [H])
        have hFloor' : ζ*Real.log (N:ℝ)/(N:ℝ)^2≤κ-(μ-actionMean a)/(N:ℝ) := by
          have H := div_le_div_of_nonneg_right hFloor hN₀.le
          unfold κ
          convert H using 1 <;> field_simp [hN₀.ne'] <;> ring
        have H := R43_actual_late_left_switch a ℓ α κ μ ζ s (by omega) (by omega) hCube r ha (by linarith only [ha₂])
          hμ hα₀ hκ (hs _).1 hζ hLg hNsize'
          (by rw [← hry]; exact mul_le_mul_of_nonneg_left hLeft.le hT'p.le) hDev' hFloor'
        exact (not_le_of_gt hActive H).elim
    · have hy : actionMean a<y := by
        have H := le_of_not_gt hLeft
        rw [abs_of_nonneg (sub_nonneg.mpr H)] at hDiff
        have h := mul_nonneg hA hβ.le
        linarith only [hDiff,h]
      have hLower : A*β≤y-actionMean a := by
        rw [abs_of_pos (sub_pos.mpr hy)] at hDiff
        exact hDiff.le
      have hY : y≤left := (div_le_iff₀ hT'p).2 (by rw [mul_comm left]; exact hCut.le)
      obtain ⟨hY₁,hY₂⟩ := R43_right_interface_deviation a μ ρ y E hμ ha haμ hb hρ hρtiny hρE haClose hY
      have hm : |a-μ|≤(2*Real.sqrt Sb)*β := by nlinarith only [ha2b,hBsc,abs_of_nonneg hb]
      obtain ⟨θ,hθ,hθE,hyy,hMatch,hQ⟩ := R43_right_spatial_overlap a μ y T A (2*Real.sqrt Sb) E R
        ha ha₂ hT (by positivity) hR.le hA₁ (by nlinarith only [hA₂]) hy hY₁ hY₂ hLower hm
      have H := Hright a p θ μ κ s N n hκ hN ha haμ hp hp' hθ hθE (by unfold n; omega)
        (by omega) hMon (hs _).1 (hs _).2 hμ (by simpa only [one_mul] using hMatch)
        (by simpa only [en] using hQ)
      have hh : r=T'*saddleMean a θ := by rw [← hyy,hry]
      exact hMono.trans (by simpa only [en,en',← hh,T'] using H)

#print axioms R43_global_finite_matched_assembly
end StrongMaximalEndpoint
