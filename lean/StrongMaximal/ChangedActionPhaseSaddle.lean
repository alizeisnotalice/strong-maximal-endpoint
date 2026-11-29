import StrongMaximal.ChangedActionPhaseLeftEnvelope

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R41_saddleMean_window (a u v : ℝ) (ha : |a| ≤ 3)
    (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1/12) :
    v-u ≤ saddleMean a v-saddleMean a u ∧ saddleMean a v-saddleMean a u ≤ 13*(v-u) := by
  let S := Icc u v
  let y := saddleMean a
  let f := fun t => y t-t
  let g := fun t => 13*t-y t
  have h (t : ℝ) (ht : t∈S) : t<1 := ht.2.trans_lt (h1.trans_lt (by norm_num))
  have hF (t : ℝ) (ht : t∈S) : HasDerivAt f (tiltedVariance a t-1) t :=
    (R41_saddleMean_hasDerivAt_variance a t (h t ht)).sub (hasDerivAt_id t)
  have hG (t : ℝ) (ht : t∈S) : HasDerivAt g (13-tiltedVariance a t) t := by
    convert (((hasDerivAt_id t).const_mul (13:ℝ)).sub
      (R41_saddleMean_hasDerivAt_variance a t (h t ht))) using 1
    · rfl
    · ring
  have hf : MonotoneOn f S := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈S := interior_subset ht
      rw [(hF t ht').deriv]
      exact sub_nonneg.mpr (tiltedVariance_one_le a t (h0.trans ht'.1) (h t ht'))
  have hg : MonotoneOn g S := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact fun t ht => (hG t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈S := interior_subset ht
      rw [(hG t ht').deriv]
      exact sub_nonneg.mpr (tiltedVariance_le_thirteen a t ha (ht'.2.trans h1))
  have F := hf ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
  have G := hg ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
  dsimp [f,g,y] at F G
  exact ⟨by linarith,by linarith⟩

theorem R41_saddleMean_positive (a θ : ℝ) (ha : 0 ≤ a) (hθ : θ < 1) :
    0 < saddleMean a θ := by
  unfold saddleMean
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr (sub_pos.mpr hθ)) (mul_nonneg ha (tiltedActionP_nonneg _ _))

theorem R41_actualPhase_at_saddle (a ℓ α η : ℝ) (s : ℕ→ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hη : η < 1) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a η
    R41_actualPhase a ℓ α s N t r =
      (R41_referenceDensity a t r/(referencePayoff a N t r).toReal) *
        (α*(actionP a/8)*(T*(saddleMean a η-ℓ)^2+
          R41_actualAuxiliaryRatio a n η*(R36_harmonic t-1))+s t) := by
  intro t T r
  let f := R41_referenceDensity a t r
  let g := R36_actualPairFullDensity a (n+13) r
  let V := (referencePayoff a N t r).toReal
  have hT : 0 < T := by dsimp [T,t]; positivity
  have hr : 0 < r := mul_pos hT (R41_saddleMean_positive a η ha hη)
  have hf : 0 < f := by
    have H := R36_referenceDensity_pos (a:=a) (n+13) hr
    simpa only [f,t,show n+13+3=n+16 by omega] using H
  have he := R36_poisson_closed_pointwise ha ℓ (n+13) r
  simp only [show n+13+3=n+16 by omega] at he
  unfold R41_actualPhase R41_poissonPotential
  rw [show R41_poisson a ℓ t r = R36_closedPoisson a ℓ (n+13) r from he]
  unfold R36_closedPoisson R41_actualAuxiliaryRatio
  change (α*(actionP a/8*(T*(f*(r/T-ℓ)^2)+g*(R36_harmonic t-1)))+s t*f)/V =
    (f/V)*(α*(actionP a/8)*(T*(saddleMean a η-ℓ)^2+(g/f)*(R36_harmonic t-1))+s t)
  rw [show r/T=saddleMean a η by unfold r; field_simp]
  field_simp
  <;> ring

/-- Every right-side reachable predecessor has a true saddle with tilt ≤2θ,
given the physical time/tilt scale. -/
theorem R41_predecessor_right_saddle (a θ r : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha3 : a ≤ 3)
    (hθ : 0 < θ) (hθ2 : 2*θ < 1/12) (hscale : 5 ≤ ((n+16:ℕ):ℝ)*θ)
    (hL : ((n+16:ℕ):ℝ)*saddleMean a 0 < r)
    (hU : r ≤ ((n+17:ℕ):ℝ)*saddleMean a θ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 2*θ ∧ r=((n+16:ℕ):ℝ)*saddleMean a η := by
  let T := ((n+16:ℕ):ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hA : |a| ≤ 3 := by rwa [abs_of_nonneg ha]
  have h1 : θ ≤ 1/12 := by linarith
  have hy : saddleMean a θ ≤ 5 :=
    (le_abs_self _).trans (saddleMean_abs_le_five a θ ha ha3 h1)
  have hStep := (R41_saddleMean_window a θ (2*θ) hA hθ.le (by linarith) hθ2.le).1
  have h := mul_le_mul_of_nonneg_left hStep hT.le
  have hU' : r ≤ T*saddleMean a (2*θ) := by
    have hU'' : r ≤ (T+1)*saddleMean a θ := by simpa only [T,show n+17=n+16+1 by omega,Nat.cast_add,Nat.cast_one] using hU
    nlinarith only [h,hU'',hy,hscale]
  let f := fun η => T*saddleMean a η
  have hf : ContinuousOn f (Icc (0:ℝ) (2*θ)) := by
    intro η hη
    exact ((R41_saddleMean_hasDerivAt_variance a η (hη.2.trans_lt
      (hθ2.trans (by norm_num)))).const_mul T).continuousAt.continuousWithinAt
  obtain ⟨η,hη,he⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ 2*θ) hf ⟨hL.le,hU'⟩
  have hp : 0 < η := by
    by_contra! hp
    have H : η=0 := le_antisymm hp hη.1
    rw [H] at he
    exact (ne_of_lt hL) he
  exact ⟨η,hp,hη.2,he.symm⟩

#print axioms R41_actualPhase_at_saddle
#print axioms R41_predecessor_right_saddle
end StrongMaximalEndpoint
