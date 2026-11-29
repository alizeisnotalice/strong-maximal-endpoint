import StrongMaximal.ChangedActionR43SignedMills

namespace StrongMaximalEndpoint
open Set MeasureTheory

noncomputable def R43_leftPrimitive (f : ℝ→ℝ) (r : ℝ) : ℝ :=
  ∫ z in Iic r,f z

theorem R43_leftPrimitive_hasDerivAt (f : ℝ→ℝ) (hf : Continuous f)
    (hI : ∀ r, IntegrableOn f (Iic r)) (r : ℝ) :
    HasDerivAt (R43_leftPrimitive f) (f r) r := by
  have e (x : ℝ) : R43_leftPrimitive f x=R43_leftPrimitive f 0+(∫ z in (0:ℝ)..x,f z) := by
    have H := intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI x)
    change R43_leftPrimitive f x-R43_leftPrimitive f 0=(∫ z in (0:ℝ)..x,f z) at H
    linarith only [H]
  have h := (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (0:ℝ) r) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add (R43_leftPrimitive f 0)
  convert h using 1
  funext x
  exact e x

theorem R43_positive_support_left_integrable {f : ℝ→ℝ} (hF : Continuous f)
    (h0 : ∀ z<0, f z=0) (r : ℝ) :
    IntegrableOn f (Iic r) := by
  have hL : IntegrableOn f (Iio 0) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Iio 0)).congr_fun
      (fun z hz => (h0 z hz).symm) measurableSet_Iio
  have hR := hF.continuousOn.integrableOn_compact (μ:=volume)
    (K:=Icc (0:ℝ) (max 0 r)) isCompact_Icc
  refine (hL.union hR).mono_set ?_
  intro z hz
  by_cases hx : z<0
  · exact Or.inl hx
  · exact Or.inr ⟨le_of_not_gt hx,hz.trans (le_max_right _ _)⟩

noncomputable def R43_finiteDeficitProfile (N : ℕ) (f : ℝ→ℝ) (r : ℝ) : ℝ :=
  (1-r/(N:ℝ))*R43_leftPrimitive f r+
    R43_leftPrimitive (fun z => z*f z) r/(N:ℝ)-R36_exponentialBackward f r

theorem R43_finiteDeficitProfile_hasDerivAt (N : ℕ) (f : ℝ→ℝ) (hf : Continuous f)
    (h0 : ∀ z<0, f z=0) (r : ℝ) :
    HasDerivAt (R43_finiteDeficitProfile N f)
      (R36_exponentialBackward f r-R43_leftPrimitive f r/(N:ℝ)) r := by
  have hfI := R43_positive_support_left_integrable hf h0
  have hg : Continuous (fun z => z*f z) := continuous_id.mul hf
  have hgI := R43_positive_support_left_integrable hg (fun z hz => by simp [h0 z hz])
  have hE := R43_positive_support_left_integrable (Real.continuous_exp.mul hf)
    (fun z hz => by simp [h0 z hz])
  have hA := R43_leftPrimitive_hasDerivAt f hf hfI r
  have hB := R43_leftPrimitive_hasDerivAt (fun z => z*f z) hg hgI r
  have hC := R36_backward_hasDerivAt f hf hE r
  have hD := (((hasDerivAt_id r).div_const (N:ℝ)).const_sub 1).mul hA
  have h := (hD.add (hB.div_const (N:ℝ))).sub hC
  convert h using 1
  · rfl
  · change _ = -(1/(N:ℝ))*R43_leftPrimitive f r+(1-r/(N:ℝ))*f r+
        (r*f r)/(N:ℝ)-(f r-R36_exponentialBackward f r)
    ring

theorem R43_finiteDeficitProfile_second (N : ℕ) (f : ℝ→ℝ) (hf : Continuous f)
    (h0 : ∀ z<0, f z=0) (r : ℝ) :
    HasDerivAt (deriv (R43_finiteDeficitProfile N f))
      ((1-1/(N:ℝ))*f r-R36_exponentialBackward f r) r := by
  have hE := R43_positive_support_left_integrable (Real.continuous_exp.mul hf)
    (fun z hz => by simp [h0 z hz])
  have hD : deriv (R43_finiteDeficitProfile N f)=
      fun x => R36_exponentialBackward f x-R43_leftPrimitive f x/(N:ℝ) :=
    funext fun x => (R43_finiteDeficitProfile_hasDerivAt N f hf h0 x).deriv
  rw [hD]
  have h := (R36_backward_hasDerivAt f hf hE r).sub
    ((R43_leftPrimitive_hasDerivAt f hf (R43_positive_support_left_integrable hf h0) r).div_const (N:ℝ))
  convert h using 1
  ring

#print axioms R43_finiteDeficitProfile_hasDerivAt
#print axioms R43_finiteDeficitProfile_second
end StrongMaximalEndpoint
