import StrongMaximal.LogFeedback

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped Topology Interval
open Function

/-- Strict left one-sided excess, represented through a primitive of f-s. -/
def sunriseLeft (P : ℝ → ℝ) : Set ℝ :=
  {x | ∃ a < x, P a < P x}

/-- Strict right one-sided excess, represented through the same primitive. -/
def sunriseRight (P : ℝ → ℝ) : Set ℝ :=
  {x | ∃ b > x, P x < P b}

/-- A contained-point interval has positive excess iff one of the two
one-sided intervals already has positive excess. -/
theorem sunrise_twoSided_eq (P : ℝ → ℝ) :
    {x : ℝ | ∃ a b, a ≤ x ∧ x ≤ b ∧ P a < P b} = sunriseLeft P ∪ sunriseRight P := by
  apply Set.ext
  intro x
  change (∃ a b, a ≤ x ∧ x ≤ b ∧ P a < P b) ↔
    (∃ a < x, P a < P x) ∨ (∃ b > x, P x < P b)
  constructor
  · rintro ⟨a,b,hax,hxb,hP⟩
    by_cases h : P a < P x
    · exact Or.inl ⟨a,lt_of_le_of_ne hax (fun ha => by subst a; exact (lt_irrefl _) h),h⟩
    · have hh := (le_of_not_gt h).trans_lt hP
      exact Or.inr ⟨b,lt_of_le_of_ne hxb (fun hb => by subst b; exact (lt_irrefl _) hh),hh⟩
  · rintro (⟨a,ha,hP⟩ | ⟨b,hb,hP⟩)
    · exact ⟨a,x,ha.le,le_rfl,hP⟩
    · exact ⟨x,b,le_rfl,hb.le,hP⟩

theorem sunriseLeft_isOpen {P : ℝ → ℝ} (hP : Continuous P) : IsOpen (sunriseLeft P) := by
  have hs : sunriseLeft P = ⋃ a : ℝ, Ioi a ∩ P ⁻¹' Ioi (P a) := by
    apply Set.ext
    intro x
    simp [sunriseLeft]
  rw [hs]
  exact isOpen_iUnion fun a => isOpen_Ioi.inter (isOpen_Ioi.preimage hP)

/-- Endpoint cancellation for each bounded component of the strict
left one-sided set. Only compact attainment of the primitive on a
closed bounded interval is used. -/
theorem sunriseLeft_component_endpoints {P : ℝ → ℝ} (hP : Continuous P)
    {a b : ℝ} (hab : a < b) (ha : a ∉ sunriseLeft P) (hb : b ∉ sunriseLeft P)
    (hcomp : Ioo a b ⊆ sunriseLeft P) : P a = P b := by
  have hrecord {x : ℝ} (hx : x ∉ sunriseLeft P) {y : ℝ} (hy : y < x) :
      P x ≤ P y := le_of_not_gt (fun hh => hx ⟨y,hy,hh⟩)
  have hba := hrecord hb hab
  by_contra he
  have hlt : P b < P a := lt_of_le_of_ne hba (Ne.symm he)
  have hnb : P ⁻¹' Iio (P a) ∈ 𝓝 b := (isOpen_Iio.preimage hP).mem_nhds hlt
  have hfirst : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hnd : P ⁻¹' Iio (P a) ∈ 𝓝[<] b := nhdsWithin_le_nhds hnb
  obtain ⟨z, hz, hzP⟩ := Filter.nonempty_of_mem (Filter.inter_mem hfirst hnd)
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hz.1.le) hP.continuousOn
  have hca : P c < P a := (hmin (right_mem_Icc.mpr hz.1.le)).trans_lt hzP
  have hac : a < c := lt_of_le_of_ne hc.1 (fun heq => by subst c; exact (lt_irrefl _) hca)
  have hcb : c < b := hc.2.trans_lt hz.2
  obtain ⟨y,hy,hyp⟩ := hcomp ⟨hac,hcb⟩
  by_cases hya : a ≤ y
  · exact (not_lt_of_ge (hmin ⟨hya,hy.le.trans hc.2⟩)) hyp
  · exact (not_lt_of_ge ((hca.le).trans (hrecord ha (lt_of_not_ge hya)))) hyp

/-- The right case is not a separate calculus assumption: reflection
and negation reduce it to the left endpoint theorem. -/
theorem sunriseRight_component_endpoints {P : ℝ → ℝ} (hP : Continuous P)
    {a b : ℝ} (hab : a < b) (ha : a ∉ sunriseRight P) (hb : b ∉ sunriseRight P)
    (hcomp : Ioo a b ⊆ sunriseRight P) : P a = P b := by
  let Q : ℝ → ℝ := fun t => -P (-t)
  have hcQ : Continuous Q := (hP.comp continuous_neg).neg
  have heq (x : ℝ) : x ∈ sunriseLeft Q ↔ -x ∈ sunriseRight P := by
    constructor
    · rintro ⟨y,hy,hP'⟩
      exact ⟨-y,neg_lt_neg hy,neg_lt_neg_iff.mp hP'⟩
    · rintro ⟨y,hy,hP'⟩
      refine ⟨-y,by linarith,?_⟩
      simpa [Q] using neg_lt_neg hP'
  have h1 : -b ∉ sunriseLeft Q := fun hh => hb (by simpa using (heq (-b)).mp hh)
  have h2 : -a ∉ sunriseLeft Q := fun hh => ha (by simpa using (heq (-a)).mp hh)
  have h3 : Ioo (-b) (-a) ⊆ sunriseLeft Q := fun x hx =>
    (heq x).mpr (hcomp ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hh := sunriseLeft_component_endpoints hcQ (neg_lt_neg hab) h1 h2 h3
  simpa [Q,eq_comm] using hh

#print axioms sunrise_twoSided_eq
#print axioms sunriseLeft_component_endpoints
#print axioms sunriseRight_component_endpoints

/-- The endpoints of each connected component of a bounded open subset
of the line are outside the open set itself. -/
theorem bounded_open_component {S : Set ℝ} (hS : IsOpen S) (hB : BddBelow S)
    (hT : BddAbove S) {x : ℝ} (hx : x ∈ S) :
    ∃ a b : ℝ, a < b ∧ a ∉ S ∧ b ∉ S ∧ connectedComponentIn S x = Ioo a b := by
  let C := connectedComponentIn S x
  have hcS : C ⊆ S := connectedComponentIn_subset _ _
  have hcO : IsOpen C := hS.connectedComponentIn
  have hC0 : x ∈ C := mem_connectedComponentIn hx
  have hC : C.Nonempty := ⟨x,hC0⟩
  have hL : BddBelow C := hB.mono hcS
  have hU : BddAbove C := hT.mono hcS
  let a := sInf C
  let b := sSup C
  have ha {y : ℝ} (hy : y ∈ C) : a < y := by
    have hle := csInf_le hL hy
    by_contra! hge
    have he : a = y := le_antisymm hle hge
    have hne : (C ∩ Iio y).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem
        (nhdsWithin_le_nhds (hcO.mem_nhds hy)) self_mem_nhdsWithin)
    obtain ⟨z,hz,hzy⟩ := hne
    apply (not_lt_of_ge (show a ≤ z from csInf_le hL hz))
    simpa only [he] using (show z < y from hzy)
  have hb {y : ℝ} (hy : y ∈ C) : y < b := by
    have hle := le_csSup hU hy
    by_contra! hge
    have he : y = b := le_antisymm hle hge
    have hne : (C ∩ Ioi y).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem
        (nhdsWithin_le_nhds (hcO.mem_nhds hy)) self_mem_nhdsWithin)
    obtain ⟨z,hz,hyz⟩ := hne
    apply (not_lt_of_ge (show z ≤ b from le_csSup hU hz))
    simpa only [← he] using (show y < z from hyz)
  have hab : a < b := (ha hC0).trans (hb hC0)
  have heq : C = Ioo a b := by
    have h1 : C ⊆ Ioo a b := fun y hy => ⟨ha hy,hb hy⟩
    refine h1.antisymm ?_
    intro y hy
    obtain ⟨l,hl,hly⟩ := exists_lt_of_csInf_lt hC hy.1
    obtain ⟨u,hu,hyu⟩ := exists_lt_of_lt_csSup hC hy.2
    have hconn : OrdConnected C := isPreconnected_connectedComponentIn.ordConnected
    exact hconn.out hl hu ⟨hly.le,hyu.le⟩
  have hal : a ∉ S := by
    intro has
    have haS : Icc a x ⊆ S := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with h | h
      · simpa [← h] using has
      · apply hcS
        rw [heq]
        exact ⟨h,hy.2.trans_lt (hb hC0)⟩
    have hac : a ∈ C := isPreconnected_Icc.subset_connectedComponentIn
      (right_mem_Icc.mpr (ha hC0).le) haS (left_mem_Icc.mpr (ha hC0).le)
    exact (lt_irrefl a) (ha hac)
  have hbu : b ∉ S := by
    intro hbs
    have hbS : Icc x b ⊆ S := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with h | h
      · simpa [h] using hbs
      · apply hcS
        rw [heq]
        exact ⟨(ha hC0).trans_le hy.1,h⟩
    have hbc : b ∈ C := isPreconnected_Icc.subset_connectedComponentIn
      (left_mem_Icc.mpr (hb hC0).le) hbS (right_mem_Icc.mpr (hb hC0).le)
    exact (lt_irrefl b) (hb hbc)
  exact ⟨a,b,hab,hal,hbu,heq⟩

#print axioms bounded_open_component

theorem sunriseRight_isOpen {P : ℝ → ℝ} (hP : Continuous P) : IsOpen (sunriseRight P) := by
  have hs : sunriseRight P = ⋃ b : ℝ, Iio b ∩ P ⁻¹' Iio (P b) := by
    apply Set.ext
    intro x
    simp [sunriseRight]
  rw [hs]
  exact isOpen_iUnion fun b => isOpen_Iio.inter (isOpen_Iio.preimage hP)

/-- Integrate an excess function over a bounded open set when the
primitive cancels on all of its genuine connected components. -/
theorem integral_excess_eq_zero_of_components {S : Set ℝ} (hS : IsOpen S)
    (hB : BddBelow S) (hT : BddAbove S) {P f : ℝ → ℝ}
    (hf : IntegrableOn f S)
    (hP : ∀ a b, a < b → (∫ t in a..b, f t) = P b - P a)
    (hcancel : ∀ a b, a < b → a ∉ S → b ∉ S → Ioo a b ⊆ S → P a = P b) :
    (∫ t in S, f t) = 0 := by
  let ι := {C : Set ℝ // ∃ x ∈ S, C = connectedComponentIn S x}
  let U : ι → Set ℝ := fun C => C.val
  have ho (C : ι) : IsOpen (U C) := by
    obtain ⟨x,hx,h⟩ := C.prop
    change IsOpen (C.val)
    rw [h]
    exact hS.connectedComponentIn
  have hn (C : ι) : (U C).Nonempty := by
    obtain ⟨x,hx,h⟩ := C.prop
    change (C.val).Nonempty
    rw [h]
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hd : Pairwise (Disjoint on U) := by
    intro C D hne
    apply Set.disjoint_left.mpr
    intro y hyC hyD
    obtain ⟨c,hcs,hc⟩ := C.prop
    obtain ⟨d,hds,hd⟩ := D.prop
    change y ∈ C.val at hyC
    change y ∈ D.val at hyD
    rw [hc] at hyC
    rw [hd] at hyD
    apply hne
    apply Subtype.ext
    exact hc.trans ((connectedComponentIn_eq hyC).trans ((connectedComponentIn_eq hyD).symm.trans hd.symm))
  have : Countable ι := hd.countable_of_isOpen_disjoint ho hn
  have hU : ⋃ C, U C = S := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨C,hxc⟩ := mem_iUnion.mp hx
      obtain ⟨c,hc,hCc⟩ := C.prop
      apply connectedComponentIn_subset S c
      simpa only [U,hCc] using hxc
    · intro hx
      exact mem_iUnion.mpr ⟨⟨connectedComponentIn S x,x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  rw [← hU] at hf ⊢
  rw [integral_iUnion (fun C => (ho C).measurableSet) hd hf]
  suffices hval : ∀ C, (∫ t in U C, f t) = 0 by simp [hval]
  intro C
  obtain ⟨x,hx,hCx⟩ := C.prop
  obtain ⟨a,b,hab,ha,hb,hint⟩ := bounded_open_component hS hB hT hx
  have hsub : Ioo a b ⊆ S := hint ▸ connectedComponentIn_subset S x
  change (∫ t in C.val, f t) = _
  rw [hCx, hint, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    hP a b hab, hcancel a b hab ha hb hsub, sub_self]

/-- The exact one-sided integral cancellation underlying the manuscript's
rising-sun bound, for bounded left excursion set. -/
theorem sunriseLeft_integral_excess {P f : ℝ → ℝ} (hP : Continuous P)
    (hB : BddBelow (sunriseLeft P)) (hT : BddAbove (sunriseLeft P))
    (hf : IntegrableOn f (sunriseLeft P))
    (hprim : ∀ a b, a < b → (∫ t in a..b, f t) = P b - P a) :
    (∫ t in sunriseLeft P, f t) = 0 :=
  integral_excess_eq_zero_of_components (sunriseLeft_isOpen hP) hB hT hf hprim
    (fun _ _ h => sunriseLeft_component_endpoints hP h)

/-- The analogous exact one-sided integral cancellation on the right. -/
theorem sunriseRight_integral_excess {P f : ℝ → ℝ} (hP : Continuous P)
    (hB : BddBelow (sunriseRight P)) (hT : BddAbove (sunriseRight P))
    (hf : IntegrableOn f (sunriseRight P))
    (hprim : ∀ a b, a < b → (∫ t in a..b, f t) = P b - P a) :
    (∫ t in sunriseRight P, f t) = 0 :=
  integral_excess_eq_zero_of_components (sunriseRight_isOpen hP) hB hT hf hprim
    (fun _ _ h => sunriseRight_component_endpoints hP h)

#print axioms sunriseLeft_integral_excess
#print axioms sunriseRight_integral_excess

/-- Inclusion-exclusion with the exact amount of deficit possible on the
full strict two-sided halo. `f` is the signed excess f_original-s. -/
theorem sunrise_union_excess_ge {P f : ℝ → ℝ} (hP : Continuous P)
    (hLB : BddBelow (sunriseLeft P)) (hLT : BddAbove (sunriseLeft P))
    (hRB : BddBelow (sunriseRight P)) (hRT : BddAbove (sunriseRight P))
    (hL : IntegrableOn f (sunriseLeft P)) (hR : IntegrableOn f (sunriseRight P))
    (hpos : Integrable (fun x => max (f x) 0))
    (hprim : ∀ a b, a < b → (∫ t in a..b, f t) = P b - P a) :
    -(∫ t, max (f t) 0) ≤ ∫ t in sunriseLeft P ∪ sunriseRight P, f t := by
  let L := sunriseLeft P
  let R := sunriseRight P
  have hLm : MeasurableSet L := (sunriseLeft_isOpen hP).measurableSet
  have hRm : MeasurableSet R := (sunriseRight_isOpen hP).measurableSet
  have hU : IntegrableOn f (L ∪ R) := hL.union hR
  have hI : IntegrableOn f (L ∩ R) := hL.mono_set inter_subset_left
  have hcancelL : (∫ t in L, f t) = 0 := sunriseLeft_integral_excess hP hLB hLT hL hprim
  have hcancelR : (∫ t in R, f t) = 0 := sunriseRight_integral_excess hP hRB hRT hR hprim
  have heq : (∫ t in L ∪ R, f t) + (∫ t in L ∩ R, f t) = 0 := by
    rw [← integral_add_measure hU hI, Measure.restrict_union_add_inter L hRm,
      integral_add_measure hL hR, hcancelL, hcancelR, add_zero]
  have hb : (∫ t in L ∩ R, f t) ≤ ∫ t, max (f t) 0 := by
    calc
      _ ≤ ∫ t in L ∩ R, max (f t) 0 := integral_mono_ae hI hpos.integrableOn
        (ae_of_all _ fun _ => le_max_left _ _)
      _ ≤ _ := setIntegral_le_integral hpos (ae_of_all _ fun _ => le_max_right _ _)
  linarith

#print axioms sunrise_union_excess_ge

end StrongMaximalEndpoint

