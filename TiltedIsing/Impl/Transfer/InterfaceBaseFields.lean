-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.Transfer.LiftMeanSlope
public import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw

/-! # Orientation fields of plane lozenge tilings

§2 [`sec:tetris`] (plane matchings) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The base datum of the joint carrier
at a site is the orientation of the lozenge anchored at the black triangle over the site
(`interfaceBlackOrientationField`).  Every dimer has a black endpoint, so a plane matching is determined by
its black orientation field, which is characterised by a local condition: every white triangle is chosen by
exactly one of its three black neighbours (`InterfaceBaseValid`).

* The black orientation field of a plane matching, and more generally of any function `f` on triangles with
  `f (lozengeNeighbor v (f v)) = f v`, is valid (`interfaceBaseValid_of_matching`).
* A valid field is the black orientation field of a plane matching (`interfaceFieldMatching`), which is
  unique (`matching_ext_of_black`).
* The map `interfaceInv` from fields to plane matchings (a fixed matching off the valid fields) is
  measurable, and commutes with the translations on the valid fields.

These are the ingredients that turn the base marginal of a stationary limit law on fields into a
`StationaryErgodicLozengeLaw` (`InterfaceBaseLozengeLaw.lean`).

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`] §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] and Lemma 6.15 [`lem:physical-reconstruction`] (the base field is the orientation field of a tiling).  Lean: the declarations below are
deterministic helpers, with no premises and no constants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped Classical

noncomputable section

/-- A field of orientations on the black triangles is valid when every white triangle is chosen by exactly
one of its three black neighbours. -/
def InterfaceBaseValid (b : ℤ × ℤ → Fin 3) : Prop :=
  ∀ w : ℤ × ℤ, ∃! i : Fin 3, b (honeycombWhiteNeighborCoord w i) = i

theorem honeycombNeighborCoord_white (w : ℤ × ℤ) (i : Fin 3) :
    honeycombNeighborCoord (honeycombWhiteNeighborCoord w i) i = w := by
  fin_cases i <;> simp [honeycombNeighborCoord, honeycombWhiteNeighborCoord]

theorem honeycombWhiteNeighborCoord_black (x : ℤ × ℤ) (i : Fin 3) :
    honeycombWhiteNeighborCoord (honeycombNeighborCoord x i) i = x := by
  fin_cases i <;> simp [honeycombNeighborCoord, honeycombWhiteNeighborCoord]

theorem honeycombWhiteNeighborCoord_add (w k : ℤ × ℤ) (i : Fin 3) :
    honeycombWhiteNeighborCoord (w + k) i = honeycombWhiteNeighborCoord w i + k := by
  fin_cases i <;> simp [honeycombWhiteNeighborCoord] <;> abel

/-- The black orientation field of a function with the lozenge property is valid. -/
theorem interfaceBaseValid_of_matching (f : HexVertex → Fin 3)
    (hf : ∀ v, f (lozengeNeighbor v (f v)) = f v) :
    InterfaceBaseValid (fun x => f (blackVertex x)) := by
  intro w
  have hw : f (blackVertex (honeycombWhiteNeighborCoord w (f (whiteVertex w)))) =
      f (whiteVertex w) := by
    have := hf (whiteVertex w)
    simpa [lozengeNeighbor, whiteVertex] using this
  refine ⟨f (whiteVertex w), hw, fun i hi => ?_⟩
  have hb := hf (blackVertex (honeycombWhiteNeighborCoord w i))
  have hi' : f (blackVertex (honeycombWhiteNeighborCoord w i)) = i := hi
  rw [hi'] at hb
  simp only [lozengeNeighbor, blackVertex, honeycombNeighborCoord_white, if_true] at hb
  exact hb.symm

theorem interfaceBaseValid_field (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    InterfaceBaseValid (interfaceBlackOrientationField M) :=
  interfaceBaseValid_of_matching M.val M.property.2

theorem interfaceBaseValid_zero : InterfaceBaseValid (fun _ : ℤ × ℤ => (0 : Fin 3)) :=
  fun _ => ⟨0, rfl, fun _ hi => hi.symm⟩

theorem interfaceBaseValid_shift {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b) (k : ℤ × ℤ) :
    InterfaceBaseValid (fun x => b (x + k)) := by
  intro w
  obtain ⟨i, hi, hu⟩ := hb (w + k)
  refine ⟨i, ?_, fun j hj => hu j ?_⟩
  · simpa [honeycombWhiteNeighborCoord_add] using hi
  · simpa [honeycombWhiteNeighborCoord_add] using hj

/-! ## The matching of a valid field -/

/-- The orientation function of the matching determined by a field: the field on black triangles, and on a
white triangle an orientation chosen by a black neighbour (unique for a valid field). -/
def interfaceFieldFun (b : ℤ × ℤ → Fin 3) (v : HexVertex) : Fin 3 :=
  if v.2 then b v.1 else Classical.epsilon (fun i => b (honeycombWhiteNeighborCoord v.1 i) = i)

theorem interfaceFieldFun_black (b : ℤ × ℤ → Fin 3) (y : ℤ × ℤ) :
    interfaceFieldFun b (blackVertex y) = b y := by
  simp [interfaceFieldFun, blackVertex]

theorem interfaceFieldFun_white {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b) (w : ℤ × ℤ)
    (i : Fin 3) (hi : b (honeycombWhiteNeighborCoord w i) = i) :
    interfaceFieldFun b (whiteVertex w) = i := by
  have h : ∃ i, b (honeycombWhiteNeighborCoord w i) = i := ⟨i, hi⟩
  obtain ⟨j, -, hu⟩ := hb w
  have e : interfaceFieldFun b (whiteVertex w) =
      Classical.epsilon (fun i => b (honeycombWhiteNeighborCoord w i) = i) := by
    simp [interfaceFieldFun, whiteVertex]
  rw [e, hu _ (Classical.epsilon_spec h), hu _ hi]

theorem interfaceFieldFun_white_witness {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b) (w : ℤ × ℤ) :
    b (honeycombWhiteNeighborCoord w (interfaceFieldFun b (whiteVertex w))) =
      interfaceFieldFun b (whiteVertex w) := by
  obtain ⟨i, hi, -⟩ := hb w
  rw [interfaceFieldFun_white hb w i hi]
  exact hi

theorem lozengeNeighbor_blackVertex (x : ℤ × ℤ) (i : Fin 3) :
    lozengeNeighbor (blackVertex x) i = whiteVertex (honeycombNeighborCoord x i) := by
  simp [lozengeNeighbor, blackVertex]

theorem lozengeNeighbor_whiteVertex (x : ℤ × ℤ) (i : Fin 3) :
    lozengeNeighbor (whiteVertex x) i = blackVertex (honeycombWhiteNeighborCoord x i) := by
  simp [lozengeNeighbor, whiteVertex]

theorem interfaceFieldFun_prop {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b) (v : HexVertex) :
    interfaceFieldFun b (lozengeNeighbor v (interfaceFieldFun b v)) = interfaceFieldFun b v := by
  obtain ⟨x, c⟩ := v
  cases c
  · change interfaceFieldFun b (lozengeNeighbor (whiteVertex x) (interfaceFieldFun b (whiteVertex x))) =
      interfaceFieldFun b (whiteVertex x)
    rw [lozengeNeighbor_whiteVertex, interfaceFieldFun_black]
    exact interfaceFieldFun_white_witness hb x
  · change interfaceFieldFun b (lozengeNeighbor (blackVertex x) (interfaceFieldFun b (blackVertex x))) =
      interfaceFieldFun b (blackVertex x)
    rw [interfaceFieldFun_black, lozengeNeighbor_blackVertex]
    exact interfaceFieldFun_white hb _ _ (by rw [honeycombWhiteNeighborCoord_black])

/-- The plane matching whose black orientation field is a given valid field. -/
def interfaceFieldMatching (b : ℤ × ℤ → Fin 3) (hb : InterfaceBaseValid b) : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  ⟨interfaceFieldFun b, by
    intro v w h
    simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_bot,
      sub_eq_zero] at h
    rw [Prod.ext h.1 h.2], interfaceFieldFun_prop hb⟩

theorem interfaceBlackOrientationField_fieldMatching (b : ℤ × ℤ → Fin 3)
    (hb : InterfaceBaseValid b) :
    interfaceBlackOrientationField (interfaceFieldMatching b hb) = b := by
  funext x
  simp [interfaceBlackOrientationField, interfaceFieldMatching, interfaceFieldFun, blackVertex]

/-- **A plane matching is determined by its black orientation field.** -/
theorem matching_ext_of_black (M N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (h : interfaceBlackOrientationField M = interfaceBlackOrientationField N) : M = N := by
  have hwhite : ∀ w : ℤ × ℤ, M.val (whiteVertex w) = N.val (whiteVertex w) := by
    intro w
    have hM : M.val (blackVertex (honeycombWhiteNeighborCoord w (M.val (whiteVertex w)))) =
        M.val (whiteVertex w) := by
      have := M.property.2 (whiteVertex w)
      simpa [lozengeNeighbor, whiteVertex] using this
    have hN : N.val (blackVertex (honeycombWhiteNeighborCoord w (N.val (whiteVertex w)))) =
        N.val (whiteVertex w) := by
      have := N.property.2 (whiteVertex w)
      simpa [lozengeNeighbor, whiteVertex] using this
    obtain ⟨i, -, hu⟩ := interfaceBaseValid_field M w
    have h1 := hu (M.val (whiteVertex w)) hM
    have h2 := hu (N.val (whiteVertex w)) (by
      show interfaceBlackOrientationField M _ = _
      rw [h]
      exact hN)
    rw [h1, h2]
  apply Subtype.ext
  funext ⟨x, c⟩
  cases c
  · exact hwhite x
  · exact congrFun h x

/-- The inverse of the black orientation field: the matching of a valid field, a fixed matching off the
valid fields. -/
def interfaceInv (b : ℤ × ℤ → Fin 3) : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  if hb : InterfaceBaseValid b then interfaceFieldMatching b hb
  else interfaceFieldMatching _ interfaceBaseValid_zero

theorem interfaceBlackOrientationField_interfaceInv {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b) :
    interfaceBlackOrientationField (interfaceInv b) = b := by
  unfold interfaceInv
  rw [dif_pos hb, interfaceBlackOrientationField_fieldMatching]

theorem interfaceInv_field (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    interfaceInv (interfaceBlackOrientationField M) = M :=
  matching_ext_of_black _ _
    (interfaceBlackOrientationField_interfaceInv (interfaceBaseValid_field M))

/-- Translating the matching of a valid field by `-k` is the matching of the shifted field. -/
theorem translatePlaneMatching_interfaceInv {b : ℤ × ℤ → Fin 3} (hb : InterfaceBaseValid b)
    (k : ℤ × ℤ) :
    translatePlaneMatching (-k) (interfaceInv b) = interfaceInv (fun x => b (x + k)) := by
  apply matching_ext_of_black
  rw [interfaceBlackOrientationField_interfaceInv (interfaceBaseValid_shift hb k)]
  funext x
  have := congrFun (interfaceBlackOrientationField_interfaceInv hb) (x + k)
  simpa [interfaceBlackOrientationField, translatePlaneMatching, translateHex, blackVertex] using this

/-! ## Measurability -/

/-- A function of a field that depends only on a finite box of sites is measurable. -/
theorem measurable_of_base_box {Y : Type*} [MeasurableSpace Y] (B : Finset (ℤ × ℤ))
    (f : (ℤ × ℤ → Fin 3) → Y)
    (h : ∀ b b' : ℤ × ℤ → Fin 3, (∀ z ∈ B, b z = b' z) → f b = f b') : Measurable f := by
  let r : (ℤ × ℤ → Fin 3) → (B → Fin 3) := fun b z => b z.1
  let e : (B → Fin 3) → (ℤ × ℤ → Fin 3) := fun s z => if hz : z ∈ B then s ⟨z, hz⟩ else 0
  have hr : Measurable r := measurable_pi_iff.mpr fun z => measurable_pi_apply z.1
  have hfe : Measurable (f ∘ e) := measurable_of_countable _
  have hf : f = (f ∘ e) ∘ r := by
    funext b
    refine h b _ fun z hz => ?_
    simp [e, r, hz]
  rw [hf]
  exact hfe.comp hr

/-- A set of fields determined by a finite box of sites is measurable. -/
theorem measurableSet_of_base_box (B : Finset (ℤ × ℤ)) (P : (ℤ × ℤ → Fin 3) → Prop)
    (h : ∀ b b' : ℤ × ℤ → Fin 3, (∀ z ∈ B, b z = b' z) → (P b ↔ P b')) :
    MeasurableSet {b | P b} := by
  have hm : Measurable (fun b => decide (P b)) :=
    measurable_of_base_box B _ fun b b' hbb => by simp [h b b' hbb]
  have e : {b | P b} = (fun b => decide (P b)) ⁻¹' {true} := by
    ext b
    simp
  rw [e]
  exact hm (measurableSet_singleton true)

/-- The valid fields form a measurable set. -/
theorem measurableSet_interfaceBaseValid : MeasurableSet {b : ℤ × ℤ → Fin 3 | InterfaceBaseValid b} := by
  have e : {b : ℤ × ℤ → Fin 3 | InterfaceBaseValid b} =
      ⋂ w : ℤ × ℤ, {b | ∃! i : Fin 3, b (honeycombWhiteNeighborCoord w i) = i} := by
    ext b
    simp [InterfaceBaseValid]
  rw [e]
  refine MeasurableSet.iInter fun w => measurableSet_of_base_box
    (Finset.univ.image (honeycombWhiteNeighborCoord w)) _ fun b b' hbb => ?_
  have hh : ∀ i : Fin 3, b (honeycombWhiteNeighborCoord w i) = b' (honeycombWhiteNeighborCoord w i) :=
    fun i => hbb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [hh]

theorem interfaceFieldFun_local (B : Finset (ℤ × ℤ)) (v : HexVertex)
    (hB : v.1 ∈ B ∧ ∀ i, honeycombWhiteNeighborCoord v.1 i ∈ B) (b b' : ℤ × ℤ → Fin 3)
    (h : ∀ z ∈ B, b z = b' z) : interfaceFieldFun b v = interfaceFieldFun b' v := by
  unfold interfaceFieldFun
  split_ifs
  · exact h _ hB.1
  · have hp : (fun i => b (honeycombWhiteNeighborCoord v.1 i) = i) =
        (fun i => b' (honeycombWhiteNeighborCoord v.1 i) = i) :=
      funext fun i => by rw [h _ (hB.2 i)]
    rw [hp]

theorem interfaceInv_val (b : ℤ × ℤ → Fin 3) (v : HexVertex) :
    (interfaceInv b).val v =
      if InterfaceBaseValid b then interfaceFieldFun b v else interfaceFieldFun (fun _ => 0) v := by
  unfold interfaceInv
  by_cases hb : InterfaceBaseValid b <;> simp [hb, interfaceFieldMatching]

/-- The inverse of the black orientation field is measurable. -/
theorem measurable_interfaceInv : Measurable interfaceInv := by
  have hv : ∀ v : HexVertex, Measurable (fun b : ℤ × ℤ → Fin 3 => (interfaceInv b).val v) := by
    intro v
    have e : (fun b : ℤ × ℤ → Fin 3 => (interfaceInv b).val v) = fun b =>
        if InterfaceBaseValid b then interfaceFieldFun b v else interfaceFieldFun (fun _ => 0) v := by
      funext b
      exact interfaceInv_val b v
    rw [e]
    refine Measurable.ite measurableSet_interfaceBaseValid ?_ measurable_const
    exact measurable_of_base_box (insert v.1 (Finset.univ.image (honeycombWhiteNeighborCoord v.1)))
      _ fun b b' hbb => interfaceFieldFun_local _ v
        ⟨Finset.mem_insert_self _ _, fun i => Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ b b' hbb
  have h2 : Measurable (fun b : ℤ × ℤ → Fin 3 => ((interfaceInv b).val : HexVertex → Fin 3)) :=
    measurable_pi_iff.mpr hv
  exact Measurable.subtype_mk (f := fun b => (interfaceInv b).val)
    (h := fun b => (interfaceInv b).property) h2

end

end TiltedIsing.Impl.Transfer

end
