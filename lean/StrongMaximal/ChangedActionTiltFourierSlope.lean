import StrongMaximal.ChangedActionTiltFourierTailBudget

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex

theorem R41_gaussian_power_even (a θ : ℝ) (t j : ℕ) :
    Function.Even (fun u => iteratedDeriv j (fun η => (R41_gaussianFactor a η u)^t) θ) := by
  intro u
  simp only [R41_gaussianFactor,R41_gaussianRaw,neg_sq]

theorem R41_low_gaussian_slope_zero (a θ : ℝ) (t j : ℕ) :
    (∫ u in Icc (-1:ℝ) 1, R41_fourierCoefficient 1 0 u*
      iteratedDeriv j (fun η => (R41_gaussianFactor a η u)^t) θ)=0 := by
  let S := Icc (-1:ℝ) 1
  let f := fun u : ℝ => R41_fourierCoefficient 1 0 u*
      iteratedDeriv j (fun η => (R41_gaussianFactor a η u)^t) θ
  have hodd : Function.Odd f := by
    intro u
    unfold f
    have he := R41_gaussian_power_even a θ t j u
    dsimp only at he
    rw [he]
    simp only [R41_fourierCoefficient,Complex.ofReal_zero,neg_zero,zero_mul,
      Complex.exp_zero,one_mul,pow_one,Complex.ofReal_neg,neg_neg,neg_mul]
  have hS (u : ℝ) : -u∈S ↔ u∈S := by
    change (-1≤ -u ∧ -u≤1) ↔ (-1≤u ∧ u≤1)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have ht : Function.Odd (S.indicator f) := by
    intro u
    by_cases hu : u∈S
    · rw [indicator_of_mem ((hS u).2 hu),indicator_of_mem hu,hodd]
    · rw [indicator_of_notMem (mt (hS u).1 hu),indicator_of_notMem hu,neg_zero]
  change ∫ u in S, f u = 0
  rw [← integral_indicator measurableSet_Icc]
  exact R41_integral_complex_odd_zero ht

theorem R41_low_center_slope_norm :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ : ℝ) (n j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → 0<n → j≤3 →
      ‖∫ u in Icc (-1:ℝ) 1, R41_fourierJetKernel a (n+4) 1 j 0 θ u‖ ≤
        C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨C,hC,h⟩ := R41_actual_power_lowFreq_slope_integral
  refine ⟨C,hC,?_⟩
  intro a θ n j ha h0 h1 hn hj
  let S := Icc (-1:ℝ) 1
  let t := n+4
  let F := R41_fourierJetKernel a t 1 j 0 θ
  let G := fun u => R41_fourierCoefficient 1 0 u*
    iteratedDeriv j (fun η => (R41_gaussianFactor a η u)^t) θ
  let D := fun u => R41_fourierCoefficient 1 0 u*
    iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t-
      (R41_gaussianFactor a η u)^t) θ
  have hθ : θ<1 := h1.trans_lt (by norm_num)
  have cC : Continuous (R41_fourierCoefficient 1 0) := by unfold R41_fourierCoefficient; fun_prop
  have cG : Continuous G := cC.mul
    (R41_eta_jet_continuous_freq (R41_gaussianFactor_joint_smooth.pow t) a θ hθ j)
  have cD : Continuous D := cC.mul (R41_eta_jet_continuous_freq
    ((R41_trueCenteredFactor_joint_smooth.pow t).sub (R41_gaussianFactor_joint_smooth.pow t)) a θ hθ j)
  have he : F = fun u => D u+G u := by
    funext u
    have hp := R41_eta_slice_smooth (R41_trueCenteredFactor_joint_smooth.pow t) a u
    have hq := R41_eta_slice_smooth (R41_gaussianFactor_joint_smooth.pow t) a u
    have hx : θ∈Iio (1:ℝ) := hθ
    have hp' := ((hp θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)).of_le (m:=j) le_top
    have hq' := ((hq θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)).of_le (m:=j) le_top
    unfold F D G R41_fourierJetKernel
    rw [iteratedDeriv_fun_sub hp' hq']
    ring
  change ‖∫ u in S, F u‖≤_
  rw [he,integral_add cD.integrableOn_Icc cG.integrableOn_Icc]
  have hs : (∫ u in S,G u)=0 := R41_low_gaussian_slope_zero a θ t j
  rw [hs,add_zero]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hEq : (fun u => ‖D u‖) = fun u => |u| *
    ‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t-(R41_gaussianFactor a η u)^t) θ‖ := by
    funext u
    unfold D
    rw [norm_mul,R41_fourierCoefficient_norm,pow_one]
  rw [hEq]
  exact h a θ n j ha h0 h1 hn hj

#print axioms R41_low_gaussian_slope_zero
#print axioms R41_low_center_slope_norm
end StrongMaximalEndpoint
