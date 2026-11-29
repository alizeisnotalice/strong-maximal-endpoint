import StrongMaximal.ChangedActionR36CorrectionBudget
import StrongMaximal.ChangedActionR36PotentialSecond
import StrongMaximal.ChangedActionR36PhysicalAuxSecond

namespace StrongMaximalEndpoint

set_option maxHeartbeats 1900000 in
theorem R36_actual_potential_second_everywhere (a ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (ha' : |a|≤3) (n : ℕ) (hn : 0<n) :
    Differentiable ℝ (deriv (R41_poissonPotential a ℓ α s (n+16))) := by
  intro x
  let t := n+16
  let y := (t:ℝ)*saddleMean a 0
  let w := y-x
  have ha₀ : |(1-(0:ℝ))*a|≤3 := by simpa only [sub_zero,one_mul] using ha'
  have ep : n+13+3=t := by unfold t; omega
  obtain ⟨d_f,hf,_⟩ := R36_signed_physical_density_second a 0 (p:=n+13) (by omega) ha₀ (by norm_num) w
  simp only [ep] at hf
  change HasDerivAt (deriv (R41_referenceDensity a t)) d_f (y-w) at hf
  rw [show y-w=x by unfold w; ring] at hf
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,hG⟩ := R36_physical_auxiliary_second
  obtain ⟨d_g,hg,_⟩ := hG a 0 (-w) n ha₀ (by norm_num) hn
  change HasDerivAt (deriv (R36_actualPairFullDensity a (n+13))) d_g (y+(-w)) at hg
  rw [show y+(-w)=x by unfold w; ring] at hg
  exact (R36_actual_potential_second a ℓ α s ha ha' n hn x d_f d_g hf hg).differentiableAt

theorem R36_actual_correction_second_budget (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (x W : ℝ) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    let F := R36_nonlinearCorrection a ℓ α s N t
    let w := fun x => U x/v x
    0 ≤ w x → w x≤W →
    DifferentiableAt ℝ (deriv F) x ∧
    |deriv (deriv F) x|≤Real.exp W*
      (W^2*|deriv (deriv v) x|+|deriv (deriv U) x|+v x*(deriv w x)^2) := by
  intro t v U F w hw hW
  have hU : DifferentiableAt ℝ (deriv U) x :=
    R36_actual_potential_second_everywhere a ℓ α s ha ha' n hn x
  have H := (R36_actual_correction_jet_budget a μ ℓ α s hN ha ha' hμ n hn x W hw hW).2
  obtain ⟨d,hd,hB⟩ := H _ hU.hasDerivAt
  exact ⟨hd.differentiableAt,hd.deriv.symm ▸ hB⟩

#print axioms R36_actual_potential_second_everywhere
#print axioms R36_actual_correction_second_budget
end StrongMaximalEndpoint
