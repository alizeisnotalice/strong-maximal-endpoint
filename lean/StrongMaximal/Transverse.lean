import StrongMaximal.LineHalo

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ENNReal

section Transverse
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def transverseHalo (f : X × ℝ → ℝ) (s : ℝ) : Set (X × ℝ) :=
  {p | p.2 ∈ lineStrictHalo (fun t => f (p.1,t)) s}

theorem lineStrictHalo_sharp_lintegral {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ t, 0 ≤ f t) {l u s : ℝ} (hs : 0 < s) (hsupp : ∀ t ∉ Icc l u, f t = 0) :
    ENNReal.ofReal s * volume (lineStrictHalo f s) ≤
      (∫⁻ t in lineStrictHalo f s, ENNReal.ofReal (f t)) +
        ∫⁻ t, ENNReal.ofReal (max (f t - s) 0) := by
  have hh := lineStrictHalo_sharp_primitive hf hpos hs hsupp
  have hfin : volume (lineStrictHalo f s) ≠ ∞ := ne_of_lt
    ((measure_mono (lineStrictHalo_bounded hf hpos hs hsupp)).trans_lt (by simp [Real.volume_Icc]))
  have hm : Integrable (fun t => max (f t - s) 0) := by
    apply hf.mono' (((hf.aemeasurable.sub aemeasurable_const).max
      aemeasurable_const).aestronglyMeasurable)
    apply ae_of_all
    intro t
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    change max (f t-s) 0 ≤ f t
    exact max_le (by linarith) (hpos t)
  have hh₀ : 0 ≤ ∫ t in lineStrictHalo f s, f t := integral_nonneg (fun t => hpos t)
  have hm₀ : 0 ≤ ∫ t, max (f t - s) 0 := integral_nonneg (fun _ => le_max_right _ _)
  have he := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_add hh₀ hm₀,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hpos),
    ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => le_max_right _ _)] at he
  exact he

/-- The transverse integration step of the sharp directional bound, directly
on product Lebesgue slices. The explicit measurability premise will be
discharged by the countable rational-interval representation. -/
theorem transverseHalo_sharp_lintegral {f : X × ℝ → ℝ} {l u s : ℝ}
    (hm : Measurable f) (hfi : ∀ᵐ x ∂μ, Integrable (fun t => f (x,t))) (hn : ∀ p, 0 ≤ f p)
    (hs : 0 < s) (hsp : ∀ (x : X) (t : ℝ), t ∉ Icc l u → f (x,t) = 0)
    (hD : MeasurableSet (transverseHalo f s)) :
    ENNReal.ofReal s * (μ.prod volume) (transverseHalo f s) ≤
      (∫⁻ p in transverseHalo f s, ENNReal.ofReal (f p) ∂μ.prod volume) +
      ∫⁻ p, ENNReal.ofReal (max (f p - s) 0) ∂μ.prod volume := by
  let L := transverseHalo f s
  let F : X × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (f p)
  let G : X × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (max (f p - s) 0)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hm
  have hG : Measurable G := by
    unfold G
    exact ENNReal.measurable_ofReal.comp ((hm.sub measurable_const).max measurable_const)
  have hFI : Measurable (L.indicator F) := hF.indicator hD
  change ENNReal.ofReal s * (μ.prod volume) L ≤ _ + ∫⁻ p, G p ∂μ.prod volume
  rw [Measure.prod_apply hD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hD, lintegral_prod _ hFI.aemeasurable, lintegral_prod _ hG.aemeasurable,
    ← lintegral_add_left (Measurable.lintegral_prod_right' hFI)]
  apply lintegral_mono_ae
  filter_upwards [hfi] with x hx
  have hpre : Prod.mk x ⁻¹' L = lineStrictHalo (fun t => f (x,t)) s := rfl
  have hind : (fun t : ℝ => L.indicator F (x,t)) =
      (lineStrictHalo (fun t => f (x,t)) s).indicator (fun t => ENNReal.ofReal (f (x,t))) := by
    funext t
    rfl
  rw [hpre, hind, lintegral_indicator (hpre ▸ hD.preimage (measurable_prodMk_left (x := x)))]
  exact lineStrictHalo_sharp_lintegral hx (fun t => hn (x,t)) hs (hsp x)

theorem measure_input_superlevel_le_transverseHalo {f : X × ℝ → ℝ} {s : ℝ}
    (hm : Measurable f) (hfi : ∀ᵐ x ∂μ, Integrable (fun t => f (x,t)))
    (hD : MeasurableSet (transverseHalo f s)) :
    (μ.prod volume) {p | s < f p} ≤ (μ.prod volume) (transverseHalo f s) := by
  apply measure_mono_ae
  have hp : MeasurableSet {p : X × ℝ | s < f p → p ∈ transverseHalo f s} := by
    convert (measurableSet_lt (measurable_const (a := s)) hm).compl.union hD using 1
    apply Set.ext
    intro p
    change (s < f p → p ∈ transverseHalo f s) ↔ (¬ s < f p ∨ p ∈ transverseHalo f s)
    exact imp_iff_not_or
  change ∀ᵐ p ∂μ.prod volume, s < f p → p ∈ transverseHalo f s
  rw [Measure.ae_prod_iff_ae_ae hp]
  filter_upwards [hfi] with x hx
  exact ae_input_superlevel_in_lineHalo hx s

#print axioms transverseHalo_sharp_lintegral
#print axioms measure_input_superlevel_le_transverseHalo
/-- A rational-endpoint representation of a strict halo. Crucially, no
continuity of f is required for this equality. -/
theorem lineStrictHalo_eq_rational {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ t, 0 ≤ f t) {s : ℝ} (hs : 0 < s) :
    lineStrictHalo f s = ⋃ q : ℚ × ℚ, {x | (q.1 : ℝ) ≤ x ∧ x ≤ (q.2 : ℝ) ∧
      s*((q.2 : ℝ)-(q.1 : ℝ)) < ∫ t in Icc (q.1 : ℝ) (q.2 : ℝ), f t} := by
  apply Set.ext
  intro x
  rw [mem_iUnion]
  constructor
  · rintro ⟨a,b,hax,hxb,hcert⟩
    let δ := ((∫ t in Icc a b, f t)-s*(b-a))/s
    have hd : 0 < δ := div_pos (sub_pos.mpr hcert) hs
    obtain ⟨p,hp,ha⟩ := exists_rat_btwn (show a-δ/2 < a by linarith)
    obtain ⟨q,hb,hq⟩ := exists_rat_btwn (show b < b+δ/2 by linarith)
    refine ⟨(p,q),ha.le.trans hax,hxb.trans hb.le,?_⟩
    change s*((q : ℝ)-(p : ℝ)) < ∫ t in Icc (p : ℝ) (q : ℝ), f t
    have hmass : (∫ t in Icc a b, f t) ≤ ∫ t in Icc (p : ℝ) (q : ℝ), f t :=
      setIntegral_mono_set hf.integrableOn (ae_of_all _ hpos)
        (Filter.Eventually.of_forall (Icc_subset_Icc ha.le hb.le))
    have hd_eq : s*δ = (∫ t in Icc a b, f t)-s*(b-a) := by
      dsimp only [δ]
      field_simp [hs.ne']
    have hle := mul_lt_mul_of_pos_left (show (q : ℝ)-(p : ℝ) < b-a+δ by linarith) hs
    exact (by nlinarith : s*((q : ℝ)-(p : ℝ)) < ∫ t in Icc a b, f t).trans_le hmass
  · rintro ⟨⟨p,q⟩,hp,hq,hcert⟩
    exact ⟨p,q,hp,hq,hcert⟩

/-- Measurability of a transverse halo despite arbitrary measurable
variation of the fibres. Each rational interval average is measurable. -/
theorem measurable_transverseHalo {f : X × ℝ → ℝ} {s : ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p) (hs : 0 < s)
    (hfi : ∀ x, Integrable (fun t => f (x,t))) :
    MeasurableSet (transverseHalo f s) := by
  have hset : transverseHalo f s = ⋃ q : ℚ × ℚ,
      {p | (q.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (q.2 : ℝ) ∧
        s*((q.2 : ℝ)-(q.1 : ℝ)) < ∫ t in Icc (q.1 : ℝ) (q.2 : ℝ), f (p.1,t)} := by
    apply Set.ext
    intro p
    have h := lineStrictHalo_eq_rational (hfi p.1) (fun t => hn (p.1,t)) hs
    change (p.2 ∈ lineStrictHalo (fun t => f (p.1,t)) s) ↔ _
    rw [h, mem_iUnion, mem_iUnion]
    rfl
  rw [hset]
  apply MeasurableSet.iUnion
  intro q
  have hmeas : Measurable (fun x : X => ∫ t in Icc (q.1 : ℝ) (q.2 : ℝ), f (x,t)) :=
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Icc (q.1 : ℝ) (q.2 : ℝ)))).measurable
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const (hmeas.comp measurable_fst)))

#print axioms lineStrictHalo_eq_rational
#print axioms measurable_transverseHalo

end Transverse

theorem coordinateAverage_real {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ)
    (hfi : Integrable (fun t => f (Function.update x i t)))
    (hn : ∀ y, 0 ≤ f y) {a b : ℝ} (hab : a < b) :
    coordinateAverage (fun y => ENNReal.ofReal (f y)) i a b x =
      ENNReal.ofReal ((∫ t in Icc a b, f (Function.update x i t)) / (b-a)) := by
  unfold coordinateAverage
  rw [← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ fun _ => hn _),
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hab)]

/-- The actual multidimensional directional maximal operator on each
coordinate fibre has exactly the actual interval halo just analyzed. -/
theorem directional_superlevel_iff_lineHalo {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (hfi : Integrable (fun t => f (Function.update x i t)))
    (hn : ∀ y, 0 ≤ f y) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s < directionMax i (fun y => ENNReal.ofReal (f y)) x ↔
      x i ∈ lineStrictHalo (fun t => f (Function.update x i t)) s := by
  constructor
  · intro h
    unfold directionMax at h
    obtain ⟨⟨a,b⟩,h⟩ := lt_iSup_iff.mp h
    by_cases hh : a < b ∧ (a : ℝ) ≤ x i ∧ x i ≤ (b : ℝ)
    · simp only [ite_eq_left hh] at h
      have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast hh.1
      rw [coordinateAverage_real f i x hfi hn hab,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le, lt_div_iff₀ (sub_pos.mpr hab)] at h
      exact ⟨a,b,hh.2.1,hh.2.2,h⟩
    · simp [hh] at h
  · rintro ⟨a,b,hax,hxb,havg⟩
    have hab : a < b := by
      rcases eq_or_lt_of_le (hax.trans hxb) with he | h
      · subst b
        simp at havg
      · exact h
    apply lt_of_lt_of_le _ (coordinateAverage_le_directionMax _ i hab ⟨hax,hxb⟩)
    rw [coordinateAverage_real f i x hfi hn hab,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le, lt_div_iff₀ (sub_pos.mpr hab)]
    exact havg

#print axioms directional_superlevel_iff_lineHalo

noncomputable def transverseCoords {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).trans (MeasurableEquiv.prodComm)

theorem transverseCoords_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (transverseCoords i) volume
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
  exact (Measure.measurePreserving_swap).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i)

theorem transverseCoords_fst {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (transverseCoords i x).1 = fun j => x (i.succAbove j) := rfl

theorem transverseCoords_snd {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (transverseCoords i x).2 = x i := rfl

theorem transverseCoords_update {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) (t : ℝ) :
    transverseCoords i (Function.update x i t) = ((transverseCoords i x).1,t) := by
  apply Prod.ext
  · rw [transverseCoords_fst, transverseCoords_fst]
    funext j
    rw [Function.update_of_ne (i.succAbove_ne j)]
  · simp [transverseCoords_snd]

/-- Actual directional upper superlevel, integrated along real transverse
Lebesgue coordinates, with both terms of the paper’s sharp deficit inequality. -/
theorem directional_sharp_lintegral {n : ℕ} (i : Fin (n+1))
    {f : (Fin (n+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hfi : ∀ x, Integrable (fun t => f (Function.update x i t)))
    {l u s : ℝ} (hs : 0 < s) (hsp : ∀ y, y i ∉ Icc l u → f y = 0) :
    let S := {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y}
    ENNReal.ofReal s * volume S ≤
      (∫⁻ y in S, ENNReal.ofReal (f y)) +
        ∫⁻ y, ENNReal.ofReal (max (f y - s) 0) := by
  dsimp only
  let E := transverseCoords i
  let μ := (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)
  let f' : (Fin n → ℝ) × ℝ → ℝ := f ∘ E.symm
  have hE : MeasurePreserving E volume μ := transverseCoords_measurePreserving i
  have fm' : Measurable f' := hm.comp E.symm.measurable
  have hp' (p : (Fin n → ℝ) × ℝ) : 0 ≤ f' p := hn _
  have hpre (y : Fin (n+1) → ℝ) (t : ℝ) :
      f' ((E y).1,t) = f (Function.update y i t) := by
    dsimp [f']
    rw [← transverseCoords_update i y t]
    exact congrArg f (E.symm_apply_apply _)
  have hfi' (x : Fin n → ℝ) : Integrable (fun t => f' (x,t)) := by
    let y := E.symm (x,0)
    have h1 : (E y).1 = x := by simp [y]
    have he : (fun t => f' (x,t)) = (fun t => f (Function.update y i t)) := by
      funext t
      rw [← h1, hpre]
    rw [he]
    exact hfi y
  have hsp' (x : Fin n → ℝ) (t : ℝ) (ht : t ∉ Icc l u) : f' (x,t) = 0 := by
    apply hsp
    have h := transverseCoords_snd i (E.symm (x,t))
    rw [show transverseCoords i = E by rfl, E.apply_symm_apply] at h
    simpa only [← h] using ht
  let S := {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y}
  let D := transverseHalo f' s
  have hD : MeasurableSet D := measurable_transverseHalo fm' hp' hs hfi'
  have hSD : S = E ⁻¹' D := by
    apply Set.ext
    intro y
    change (ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y) ↔
      (E y).2 ∈ lineStrictHalo (fun t => f' ((E y).1,t)) s
    rw [transverseCoords_snd, show (fun t => f' ((E y).1,t)) =
      (fun t => f (Function.update y i t)) from funext (hpre y)]
    exact directional_superlevel_iff_lineHalo f i y (hfi y) hn hs
  have H := transverseHalo_sharp_lintegral (μ := (volume : Measure (Fin n → ℝ))) fm'
    (.of_forall hfi') hp' hs hsp' hD
  change ENNReal.ofReal s * volume S ≤
    (∫⁻ y in S, ENNReal.ofReal (f y)) + ∫⁻ y, ENNReal.ofReal (max (f y-s) 0)
  rw [hSD, ← Measure.map_apply E.measurable hD, hE.map_eq]
  have hrestrict : MeasurePreserving E (volume.restrict (E ⁻¹' D)) (μ.restrict D) :=
    hE.restrict_preimage_emb E.measurableEmbedding D
  have hf' : Measurable (fun p => ENNReal.ofReal (f' p)) := ENNReal.measurable_ofReal.comp fm'
  have hg' : Measurable (fun p => ENNReal.ofReal (max (f' p-s) 0)) :=
    ENNReal.measurable_ofReal.comp ((fm'.sub measurable_const).max measurable_const)
  change ENNReal.ofReal s * μ D ≤
    (∫⁻ p in D, ENNReal.ofReal (f' p) ∂μ) +
      ∫⁻ p, ENNReal.ofReal (max (f' p-s) 0) ∂μ at H
  rw [← hrestrict.lintegral_comp hf', ← hE.lintegral_comp hg'] at H
  simpa only [f', Function.comp_apply, MeasurableEquiv.symm_apply_apply] using H

#print axioms directional_sharp_lintegral

end StrongMaximalEndpoint

