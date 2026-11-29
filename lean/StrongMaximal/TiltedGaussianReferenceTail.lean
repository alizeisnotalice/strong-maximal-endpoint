import StrongMaximal.TiltedWeightedTail

namespace StrongMaximalEndpoint
open MeasureTheory Set

noncomputable def weightedTiltedGaussian (a θ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  |u| * ‖(Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖

theorem integrable_abs_pow_gaussian_quarter (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k*Real.exp (-x^2/4)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b:=1/4) (by norm_num)
    (s:=(k:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  simp only [Real.rpow_natCast] at h
  refine h.mono (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |x|^k*Real.exp (-x^2/4)),
    Real.norm_eq_abs (x^k*Real.exp (-(1/4)*x^2)),
    abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    show -x^2/4 = -(1/4)*x^2 by ring]

theorem odd_abs_gaussian_quarter_moment (m : ℕ) :
    (∫ x : ℝ, |x|^(2*m+1)*Real.exp (-x^2/4)) = 4^(m+1)*(m.factorial:ℝ) := by
  let k := 2*m+1
  let f := fun x : ℝ => x^k*Real.exp (-x^2/4)
  have hf : (fun x : ℝ => |x|^k*Real.exp (-x^2/4)) = fun x => f |x| := by
    funext x
    simp [f, sq_abs]
  change (∫ x : ℝ, |x|^k*Real.exp (-x^2/4)) = _
  rw [hf, integral_comp_abs]
  have hg := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)) (b:=1/4)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num] at hg
  simp only [Real.rpow_natCast] at hg
  have hg' : (∫ x : ℝ in Ioi 0, f x) =
      (1/4:ℝ)^(-((k:ℝ)+1)/2)*(1/2)*Real.Gamma (((k:ℝ)+1)/2) := by
    convert hg using 2 <;> unfold f <;> ring
  rw [hg', show ((k:ℝ)+1)/2=(m:ℝ)+1 by dsimp [k]; push_cast; ring,
    show -((k:ℝ)+1)/2= -((m+1:ℕ):ℝ) by dsimp [k]; push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  rw [div_pow, one_pow, one_div, inv_inv]
  ring

theorem tilted_gaussian_reference_weighted_tail (a θ L : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (hL : 0 ≤ L) :
    (∫ u in {u : ℝ | L < |u|}, weightedTiltedGaussian a θ n u) ≤
      1156*Real.exp (-L^2/4) := by
  let s : Set ℝ := {u : ℝ | L < |u|}
  let A := fun u : ℝ => |u| *Real.exp (-u^2/4)
  let B := fun u : ℝ => |u|^3*Real.exp (-u^2/4)
  let C := fun u : ℝ => |u|^5*Real.exp (-u^2/4)
  let G := fun u : ℝ => Real.exp (-L^2/4)*(A u+8*B u+8*C u)
  have hA : Integrable A := integrable_abs_pow_gaussian_quarter 1 |>.congr
    (Filter.Eventually.of_forall (by intro x; simp [A]))
  have hB : Integrable B := integrable_abs_pow_gaussian_quarter 3
  have hC : Integrable C := integrable_abs_pow_gaussian_quarter 5
  have hG : Integrable G :=
    ((hA.add (hB.const_mul 8)).add (hC.const_mul 8)).const_mul _
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ => |x|))
  have Hp (u : ℝ) (hu : u ∈ s) : weightedTiltedGaussian a θ n u ≤ G u := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hsr : 1 ≤ Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hsr0 : 0 < Real.sqrt (n:ℝ) := by linarith
    have hQ := tiltedCubicPhase_norm_le a θ u hn ha hθ0 hθ
    have hQ' : ‖tiltedCubicPhase a θ n u‖ ≤ 8*|u|^3 := by
      have h1 : |u|^3/Real.sqrt (n:ℝ) ≤ |u|^3 :=
        (div_le_iff₀ hsr0).2 (by nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg u) 3) (sub_nonneg.mpr hsr)])
      linarith only [hQ,h1,pow_nonneg (abs_nonneg u) 3]
    have hnorm : ‖1+tiltedCubicPhase a θ n u‖ ≤ 1+8*|u|^3 :=
      (norm_add_le _ _).trans (by simpa using add_le_add (le_refl (1:ℝ)) hQ')
    have hpow : |u|^4 ≤ |u|^3+|u|^5 := by
      have h := mul_nonneg (pow_nonneg (abs_nonneg u) 3)
        (show 0 ≤ 1 - |u|+|u|^2 by nlinarith only [sq_nonneg (|u| - (1/2))])
      nlinarith only [h]
    have hu' : L ≤ |u| := (show L < |u| from hu).le
    have hsq := pow_le_pow_left₀ hL hu' 2
    rw [sq_abs] at hsq
    have hexp : Real.exp (-u^2/2) ≤ Real.exp (-L^2/4)*Real.exp (-u^2/4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hsq])
    unfold weightedTiltedGaussian
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ |u| *(Real.exp (-u^2/2)*(1+8*|u|^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)) (abs_nonneg _)
      _ ≤ |u| *((Real.exp (-L^2/4)*Real.exp (-u^2/4))*(1+8*|u|^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (by positivity)) (abs_nonneg _)
      _ = Real.exp (-L^2/4)*((|u| + 8*|u|^4)*Real.exp (-u^2/4)) := by ring
      _ ≤ _ := by
        dsimp [G,A,B,C]
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-u^2/4)))
          (by positivity : 0 ≤ 8*Real.exp (-L^2/4))
        nlinarith only [h]
  have hF : IntegrableOn (weightedTiltedGaussian a θ n) s := by
    refine hG.integrableOn.mono' (by unfold weightedTiltedGaussian tiltedCubicPhase; fun_prop) ?_
    filter_upwards [ae_restrict_mem hs] with u hu
    rw [Real.norm_of_nonneg (by unfold weightedTiltedGaussian; positivity)]
    exact Hp u hu
  have hG0 (u : ℝ) : 0 ≤ G u := by dsimp [G,A,B,C]; positivity
  calc
    _ ≤ ∫ u in s, G u := integral_mono_ae hF hG.integrableOn
      (by filter_upwards [ae_restrict_mem hs] with u hu; exact Hp u hu)
    _ ≤ ∫ u, G u := setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)
    _ = _ := by
      have h1 : (∫ u, A u) = 4 := by
        simpa [A] using odd_abs_gaussian_quarter_moment 0
      have h3 : (∫ u, B u) = 16 := by
        convert odd_abs_gaussian_quarter_moment 1 using 1 <;> norm_num [B]
      have h5 : (∫ u, C u) = 128 := by
        convert odd_abs_gaussian_quarter_moment 2 using 1 <;> norm_num [C]
      have hB' : Integrable (fun u : ℝ => 8*B u) := hB.const_mul 8
      have hC' : Integrable (fun u : ℝ => 8*C u) := hC.const_mul 8
      have hAB : Integrable (fun u : ℝ => A u+8*B u) := hA.add hB'
      unfold G
      rw [integral_const_mul, integral_add hAB hC', integral_add hA hB',
        integral_const_mul, integral_const_mul, h1,h3,h5]
      ring

#print axioms tilted_gaussian_reference_weighted_tail
end StrongMaximalEndpoint
