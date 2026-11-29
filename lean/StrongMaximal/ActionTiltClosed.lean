import StrongMaximal.TiltedSpectrum

namespace StrongMaximalEndpoint

theorem tiltedActionP_closed (a θ : ℝ) :
    tiltedActionP a θ = (1 + Real.exp ((1-θ)*a))⁻¹ := by
  have he : Real.exp ((1-θ)*a) * Real.exp (a*θ) = Real.exp a := by
    rw [← Real.exp_add, show (1-θ)*a+a*θ=a by ring]
  unfold tiltedActionP actionP
  have hA : (1+Real.exp a) ≠ 0 := by positivity
  have hB : (1+Real.exp ((1-θ)*a)) ≠ 0 := by positivity
  have hD : Real.exp a+Real.exp (a*θ) ≠ 0 := by positivity
  have hh : 1+(1+Real.exp a)⁻¹*(Real.exp (a*θ)-1) =
      (Real.exp a+Real.exp (a*θ))/(1+Real.exp a) := by
    field_simp [hA]
    ring
  rw [hh]
  calc
    _ = Real.exp (a*θ)/(Real.exp a+Real.exp (a*θ)) := by
      field_simp [hA,hD]
    _ = _ := by
      apply (div_eq_iff hD).2
      calc
        _ = (Real.exp a+Real.exp (a*θ))/(1+Real.exp ((1-θ)*a)) := by
          apply (eq_div_iff hB).2
          linear_combination he
        _ = _ := by rw [div_eq_mul_inv,mul_comm]

#print axioms tiltedActionP_closed
end StrongMaximalEndpoint
