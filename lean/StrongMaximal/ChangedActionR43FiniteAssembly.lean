import StrongMaximal.ChangedActionR43Bars

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- Finite-horizon form of the actual clipped barrier assembly. The
two remaining analytic inputs are stated explicitly as the interface
comparison and the all-active inner inequalities. -/
theorem R43_actual_finite_assembly (a ℓ α κ μ b c : ℝ) (s : ℕ→ℝ) (N t₀ : ℕ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hα : 0≤α) (hs : 0 ≤ s t₀) (ht₀ : t₀≤N)
    (hSlope : ∀ t : ℕ, t₀≤t → t<N → ((t+1:ℕ):ℝ)*b≤(t:ℝ)*c)
    (hInterface : ∀ t : ℕ, t₀≤t → t<N → ∀ r : ℝ, ((t+1:ℕ):ℝ)*b≤r →
      r≤((t+1:ℕ):ℝ)*c → R43_outer μ N (t+1) r≤R43_innerPayoff a ℓ α κ s N (t+1) r)
    (hActive : ∀ t : ℕ, t₀≤t → t<N → ∀ r p : ℝ, 0≤p → p≤1 →
      r<((t+1:ℕ):ℝ)*b → R43_innerPayoff a ℓ α κ s N (t+1) r<R43_outer μ N (t+1) r →
      residualKernel p (fun x => min (R43_outer μ N t x) (R43_innerPayoff a ℓ α κ s N t x)) r ≤
        R43_innerPayoff a ℓ α κ s N (t+1) r) :
    ∀ r : ℝ, adaptiveU N r≤
      gluedSupersolution (fun k => Iic ((k:ℝ)*c)) (R43_outer μ N) (R43_innerPayoff a ℓ α κ s N)
        N (r-4*(t₀:ℝ)) := by
  let W := gluedSupersolution (fun k => Iic ((k:ℝ)*c)) (R43_outer μ N) (R43_innerPayoff a ℓ α κ s N)
  let V := fun t x => if t≤N then W t x else (⊤:ℝ≥0∞)
  have hInit (x : ℝ) : referencePayoff a N t₀ x≤V t₀ x := by
    unfold V
    rw [ite_eq_left ht₀]
    exact R43_actual_barrier_initial a ℓ α κ μ c s N t₀ ha hμ hα hs x
  have hStep (t : ℕ) (hT : t₀≤t) (r p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
      residualKernel p (V t) r≤V (t+1) r := by
    by_cases ht : t<N
    · have h1 : V t=W t := funext fun _ => if_pos ht.le
      have h2 : V (t+1)=W (t+1) := funext fun _ => if_pos (by omega)
      rw [h1,h2]
      exact R43_clip_step t b c (hSlope t hT ht)
        ((R43_outer_always_majorant μ hμ N).2 t) (hInterface t hT ht) (hActive t hT ht) r p hp hp1
    · have h2 : V (t+1) r=⊤ := if_neg (by omega)
      rw [h2]
      exact le_top
  intro r
  have H := R43_adaptiveU_le_shifted_barrier a ha N t₀ ht₀ r hInit hStep
  simpa only [V,ite_eq_left (le_refl N)] using H

#print axioms R43_actual_finite_assembly
end StrongMaximalEndpoint
