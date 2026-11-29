import StrongMaximal.ChangedActionSaddleJet
import StrongMaximal.ChangedActionTiltTelescoping

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory
open Complex

/-- Entire numerator after removing the simple exponential pole. -/
noncomputable def R41_centerNumerator (a p y : ℝ) (z : ℂ) : ℂ :=
  (1-(p:ℂ))*Complex.exp (-(y:ℂ)*z) +
    (p:ℂ)*Complex.exp (((a:ℂ)-(y:ℂ))*z)

noncomputable def R41_centerNumeratorJet (a p y : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (1-(p:ℂ))*(-(y:ℂ))^j*Complex.exp (-(y:ℂ)*z) +
    (p:ℂ)*((a:ℂ)-(y:ℂ))^j*Complex.exp (((a:ℂ)-(y:ℂ))*z)

theorem R41_centerNumeratorJet_zero (a p y : ℝ) :
    R41_centerNumeratorJet a p y 0 = R41_centerNumerator a p y := by
  funext z
  simp [R41_centerNumeratorJet,R41_centerNumerator]

theorem R41_centerNumeratorJet_hasDerivAt (a p y : ℝ) (j : ℕ) (z : ℂ) :
    HasDerivAt (R41_centerNumeratorJet a p y j)
      (R41_centerNumeratorJet a p y (j+1) z) z := by
  have h1 := (((hasDerivAt_id z).const_mul (-(y:ℂ))).cexp).const_mul ((1-(p:ℂ))*(-(y:ℂ))^j)
  have h2 := (((hasDerivAt_id z).const_mul ((a:ℂ)-(y:ℂ))).cexp).const_mul
    ((p:ℂ)*((a:ℂ)-(y:ℂ))^j)
  convert h1.add h2 using 1
  · rfl
  · simp only [R41_centerNumeratorJet, id, pow_succ]
    ring

noncomputable def R41_centerFactorComplex (a p b y : ℝ) (z : ℂ) : ℂ :=
  R41_centerNumerator a p y z/(1-(b:ℂ)*z)

noncomputable def R41_centerFactorJet1 (a p b y : ℝ) (z : ℂ) : ℂ :=
  R41_centerNumeratorJet a p y 1 z/(1-(b:ℂ)*z) +
    (b:ℂ)*R41_centerNumerator a p y z/(1-(b:ℂ)*z)^2

noncomputable def R41_centerFactorJet2 (a p b y : ℝ) (z : ℂ) : ℂ :=
  R41_centerNumeratorJet a p y 2 z/(1-(b:ℂ)*z) +
    2*(b:ℂ)*R41_centerNumeratorJet a p y 1 z/(1-(b:ℂ)*z)^2 +
    2*(b:ℂ)^2*R41_centerNumerator a p y z/(1-(b:ℂ)*z)^3

theorem R41_centerFactorComplex_hasDerivAt (a p b y : ℝ) (z : ℂ) (hz : 1-(b:ℂ)*z≠0) :
    HasDerivAt (R41_centerFactorComplex a p b y) (R41_centerFactorJet1 a p b y z) z := by
  have hn := R41_centerNumeratorJet_hasDerivAt a p y 0 z
  rw [R41_centerNumeratorJet_zero] at hn
  have hD : HasDerivAt (fun w : ℂ => 1-(b:ℂ)*w) (-(b:ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (b:ℂ)).const_sub 1
  convert hn.div hD hz using 1
  · rfl
  · unfold R41_centerFactorJet1
    field_simp [hz]
    <;> ring

theorem R41_centerFactorJet1_hasDerivAt (a p b y : ℝ) (z : ℂ) (hz : 1-(b:ℂ)*z≠0) :
    HasDerivAt (R41_centerFactorJet1 a p b y) (R41_centerFactorJet2 a p b y z) z := by
  have hn := R41_centerNumeratorJet_hasDerivAt a p y 0 z
  rw [R41_centerNumeratorJet_zero] at hn
  have hD : HasDerivAt (fun w : ℂ => 1-(b:ℂ)*w) (-(b:ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (b:ℂ)).const_sub 1
  have h1 := (R41_centerNumeratorJet_hasDerivAt a p y 1 z).div hD hz
  have h2 := (hn.const_mul (b:ℂ)).div (hD.pow 2) (pow_ne_zero 2 hz)
  convert h1.add h2 using 1
  · rfl
  · unfold R41_centerFactorJet2
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
    push_cast
    field_simp [hz]
    <;> ring

theorem R41_centerFactor_zero_jets (a p b : ℝ) :
    let y := b+a*p
    R41_centerFactorComplex a p b y 0 = 1 ∧
    R41_centerFactorJet1 a p b y 0 = 0 ∧
    R41_centerFactorJet2 a p b y 0 = ((b^2+a^2*p*(1-p):ℝ):ℂ) := by
  dsimp only
  unfold R41_centerFactorComplex R41_centerFactorJet1 R41_centerFactorJet2
    R41_centerNumeratorJet R41_centerNumerator
  simp only [mul_zero, Complex.exp_zero, mul_one, sub_zero, one_pow, div_one, pow_one]
  push_cast
  constructor
  · ring
  constructor <;> ring

noncomputable def R41_trueCenteredFactor (a θ u : ℝ) : ℂ :=
  R41_centerFactorComplex a (tiltedActionP a θ) (1-θ)⁻¹ (saddleMean a θ) ((u:ℂ)*Complex.I)

set_option maxHeartbeats 600000 in
theorem R41_trueCenteredFactor_eq_charFun (a θ u : ℝ) (hθ : θ<1) :
    charFun (centeredTiltedSum a θ 1) u = R41_trueCenteredFactor a θ u := by
  rw [centeredTiltedSum_charFun a θ u hθ 1, tiltedIncrement_charFun a θ u hθ]
  let b := 1-θ
  let p := tiltedActionP a θ
  let y := saddleMean a θ
  let z := (u:ℂ)*Complex.I
  have hb : (b:ℂ)≠0 := by exact_mod_cast (sub_pos.mpr hθ).ne'
  have h1 : (b:ℂ)-z≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [z,Complex.mul_re] at hh
    linarith [sub_pos.mpr hθ]
  have h2 : 1-(b:ℂ)⁻¹*z≠0 := by
    intro he
    apply h1
    calc
      _ = (b:ℂ)*(1-(b:ℂ)⁻¹*z) := by field_simp <;> ring
      _ = 0 := by rw [he,mul_zero]
  have hForm : (b:ℂ)/((b:ℂ)-z) = (1-(b:ℂ)⁻¹*z)⁻¹ := by
    field_simp
    <;> ring
  simp only [pow_one, Nat.cast_one, neg_one_mul]
  unfold R41_trueCenteredFactor R41_centerFactorComplex R41_centerNumerator
  push_cast
  rw [← show (b:ℂ) = 1-(θ:ℂ) by simp [b]]
  change ((b:ℂ)/((b:ℂ)-z))*((1-(p:ℂ))+(p:ℂ)*Complex.exp ((u:ℂ)*(a:ℂ)*Complex.I))*
        Complex.exp ((u:ℂ)*(-(y:ℂ))*Complex.I) =
       ((1-(p:ℂ))*Complex.exp (-(y:ℂ)*z)+(p:ℂ)*Complex.exp (((a:ℂ)-(y:ℂ))*z))/
        (1-(b:ℂ)⁻¹*z)
  rw [hForm, show (u:ℂ)*(a:ℂ)*Complex.I=(a:ℂ)*z by unfold z; ring,
    show (u:ℂ)*(-(y:ℂ))*Complex.I=-(y:ℂ)*z by unfold z; ring,
    show ((a:ℂ)-(y:ℂ))*z = (a:ℂ)*z+(-(y:ℂ)*z) by ring, Complex.exp_add]
  rw [div_eq_mul_inv]
  ring

theorem R41_charFun_centeredSum_eq_power (a θ u : ℝ) (hθ : θ<1) (n : ℕ) :
    charFun (centeredTiltedSum a θ n) u = (R41_trueCenteredFactor a θ u)^n := by
  rw [← R41_trueCenteredFactor_eq_charFun a θ u hθ,
    centeredTiltedSum_charFun a θ u hθ n, centeredTiltedSum_charFun a θ u hθ 1]
  simp only [pow_one,Nat.cast_one,neg_one_mul,mul_pow,← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem R41_imag_axis_hasDerivAt (u : ℝ) :
    HasDerivAt (fun x : ℝ => (x:ℂ)*Complex.I) Complex.I u := by
  have h := ((hasDerivAt_id u).ofReal_comp).mul_const Complex.I
  simpa using h

theorem R41_imag_axis_denom_ne (b u : ℝ) :
    1-(b:ℂ)*((u:ℂ)*Complex.I) ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp [Complex.mul_re,Complex.mul_im] at hre

noncomputable def R41_trueCenteredFactorD1 (a θ u : ℝ) : ℂ :=
  Complex.I*R41_centerFactorJet1 a (tiltedActionP a θ) (1-θ)⁻¹ (saddleMean a θ) ((u:ℂ)*Complex.I)

noncomputable def R41_trueCenteredFactorD2 (a θ u : ℝ) : ℂ :=
  -R41_centerFactorJet2 a (tiltedActionP a θ) (1-θ)⁻¹ (saddleMean a θ) ((u:ℂ)*Complex.I)

theorem R41_trueCenteredFactor_hasDerivAt (a θ u : ℝ) :
    HasDerivAt (R41_trueCenteredFactor a θ) (R41_trueCenteredFactorD1 a θ u) u := by
  have h := R41_centerFactorComplex_hasDerivAt a (tiltedActionP a θ) (1-θ)⁻¹
    (saddleMean a θ) ((u:ℂ)*Complex.I) (R41_imag_axis_denom_ne _ _)
  have h' := h.scomp_of_eq u (R41_imag_axis_hasDerivAt u) rfl
  convert h' using 1
  · rfl
  · rfl

theorem R41_trueCenteredFactorD1_hasDerivAt (a θ u : ℝ) :
    HasDerivAt (R41_trueCenteredFactorD1 a θ) (R41_trueCenteredFactorD2 a θ u) u := by
  have h := R41_centerFactorJet1_hasDerivAt a (tiltedActionP a θ) (1-θ)⁻¹
    (saddleMean a θ) ((u:ℂ)*Complex.I) (R41_imag_axis_denom_ne _ _)
  have h' := (h.scomp_of_eq u (R41_imag_axis_hasDerivAt u) rfl).const_mul Complex.I
  convert h' using 1
  · rfl
  · simp only [R41_trueCenteredFactorD2,smul_eq_mul, ← mul_assoc,Complex.I_mul_I,neg_one_mul]

theorem R41_trueCenteredFactor_zero_jets (a θ : ℝ) :
    R41_trueCenteredFactor a θ 0 = 1 ∧
    R41_trueCenteredFactorD1 a θ 0 = 0 ∧
    R41_trueCenteredFactorD2 a θ 0 = -(tiltedVariance a θ:ℂ) := by
  obtain ⟨h0,h1,h2⟩ := R41_centerFactor_zero_jets a (tiltedActionP a θ) (1-θ)⁻¹
  unfold R41_trueCenteredFactor R41_trueCenteredFactorD1 R41_trueCenteredFactorD2
  simp only [Complex.ofReal_zero,zero_mul]
  change R41_centerFactorComplex a (tiltedActionP a θ) (1-θ)⁻¹ (saddleMean a θ) 0=1 ∧
    Complex.I*R41_centerFactorJet1 a (tiltedActionP a θ) (1-θ)⁻¹ (saddleMean a θ) 0=0 ∧ _
  unfold saddleMean tiltedVariance
  rw [h0,h1,h2,mul_zero]
  exact ⟨rfl,rfl,rfl⟩

#print axioms R41_trueCenteredFactor_zero_jets
#print axioms R41_trueCenteredFactorD1_hasDerivAt
#print axioms R41_charFun_centeredSum_eq_power
#print axioms R41_centerFactor_zero_jets
#print axioms R41_centerFactorComplex_hasDerivAt
#print axioms R41_centerFactorJet1_hasDerivAt
#print axioms R41_trueCenteredFactor_eq_charFun
end StrongMaximalEndpoint
