import StrongMaximal.ChangedActionR36MainSecond
import StrongMaximal.ChangedActionR36PhysicalAuxJet
import StrongMaximal.ChangedActionR36PotentialDerivative

namespace StrongMaximalEndpoint

set_option maxHeartbeats 2200000 in
theorem R36_actual_potential_second (a ℓ α : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a) (ha' : |a|≤3)
    (n : ℕ) (hn : 0<n) (x d_f d_g : ℝ) :
    let t := n+16
    let T := (t:ℝ)
    let f := R41_referenceDensity a t
    let g := R36_actualPairFullDensity a (n+13)
    let Q := x/T-ℓ
    HasDerivAt (deriv f) d_f x → HasDerivAt (deriv g) d_g x →
    HasDerivAt (deriv (R41_poissonPotential a ℓ α s t))
      (α*(actionP a/8)*(T*d_f*Q^2+4*deriv f x*Q+2*f x/T+d_g*(R36_harmonic t-1))+s t*d_f) x := by
  intro t T f g Q hf₂ hg₂
  have hT : 0 < T := by unfold T t; positivity
  let y := T*saddleMean a 0
  have h₀ : |(1-(0:ℝ))*a|≤3 := by simpa only [sub_zero,one_mul] using ha'
  have ep : n+13+3=t := by unfold t; omega
  have hf (x : ℝ) : DifferentiableAt ℝ f x := by
    obtain ⟨H,_⟩ := R36_signed_shifted_density_derivative a 0 (p:=n+13) (by omega) h₀ (by norm_num) (y-x)
    simp only [ep] at H
    change DifferentiableAt ℝ f (y-(y-x)) at H
    simpa only [sub_sub_cancel] using H
  obtain ⟨C₀,C₁,h₀',h₁',hG⟩ := R36_physical_auxiliary_jet
  have hg (x : ℝ) : DifferentiableAt ℝ g x := by
    obtain ⟨_,H,_⟩ := hG a 0 (x-y) n h₀ (by norm_num) hn
    change DifferentiableAt ℝ g (y+(x-y)) at H
    rw [show y+(x-y)=x by ring] at H
    exact H
  let B := fun x : ℝ => x/T-ℓ
  let P := α*(actionP a/8)
  let H := R36_harmonic t-1
  have e : deriv (R41_poissonPotential a ℓ α s t)=
      fun u => P*(T*deriv f u*(B u)^2+2*f u*B u+deriv g u*H)+s t*deriv f u := by
    funext u
    have X := (R36_actual_potential_first a ℓ α s ha (n+13) u (hf u) (hg u)).deriv
    rw [ep] at X
    exact X
  have hB : HasDerivAt B (1/T) x := by simpa only [B,id_eq] using
    ((hasDerivAt_id x).div_const T).sub_const ℓ
  have h₁ : HasDerivAt (fun u => T*deriv f u) (T*d_f) x := hf₂.const_mul T
  have h₂ : HasDerivAt (fun u => 2*f u) (2*deriv f x) x := (hf x).hasDerivAt.const_mul 2
  have hz := (((h₁.mul (hB.pow 2)).add (h₂.mul hB)).add (hg₂.mul_const H)).const_mul P
  have R := hz.add (hf₂.const_mul (s t))
  rw [e]
  convert R using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,B,P,Q,H]
  field_simp [hT.ne']
  <;> ring

#print axioms R36_actual_potential_second
end StrongMaximalEndpoint
