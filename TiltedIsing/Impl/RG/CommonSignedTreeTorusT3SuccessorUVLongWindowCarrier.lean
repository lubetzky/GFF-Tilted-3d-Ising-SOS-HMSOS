-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeLongMassLeg
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeRowPinned
import Mathlib.Tactic

/-! # The tuple carrier of the native long window

The histories of the native window at order `k + 1` (`UVNativeFieldHistory T k`) are the nonzero
rows of `uvNativeFieldHistoryRow`. Those whose inputs are all small patterns are the image of the
carrier `UVSmallTupleCarrier` of the Markov step of the long mass
(`uvTaggedNative_longMass_le_of_quotientMass_and_incidentCap_allDegrees_leg`) under the injective map
`uvSmallTupleToField` (`assign` with the zero outgoing assignment). The regular length is defined on
this image and is undefined (`none`) elsewhere. The long part of the window is the sum of the rows
of the histories of regular length at least `R`; its modulus is dominated by the sum over the
carrier of the moduli of the rows (`uv_long_sum_enorm_le`), the first step of the pinned mass
estimate of the long window. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The small-pattern native tuple histories of positive degree at order `k + 1`: the carrier of
the Markov step of the long mass at fixed `k`. -/
abbrev UVSmallTupleCarrier {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    (k : ℕ) :=
  Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
    {h : UVNativeTupleHistory (fun i => (.inl (q i).val :
      TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)])) // 0 < h.degree}

/-- A small-pattern tuple history with the zero outgoing assignment is a native field history. -/
@[expose] noncomputable def uvSmallTupleToField {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} (j : UVSmallTupleCarrier D T k) : UVNativeFieldHistory T k :=
  ⟨j.2.val.assign (n := 1) (fun _ => 0), rfl⟩

/-- The emitted degree of the image history is the degree of the tuple history. -/
theorem uvSmallTupleToField_degree {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} (j : UVSmallTupleCarrier D T k) :
    physicalT3OuterEmittedDegree (uvSmallTupleToField j).val = j.2.val.degree := rfl

/-- The carrier map is injective: the small patterns are recovered from the inputs and the history
from the remaining components. -/
theorem uvSmallTupleToField_injective {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} :
    Function.Injective (uvSmallTupleToField (D := D) (T := T) (k := k)) := by
  rintro ⟨q, ⟨⟨c, S, hist⟩, hp⟩⟩ ⟨q', ⟨⟨c', S', hist'⟩, hp'⟩⟩ heq
  have h1 := congrArg Subtype.val heq
  simp only [uvSmallTupleToField, UVNativeTupleHistory.assign] at h1
  obtain ⟨hq, h2⟩ := Sigma.mk.inj_iff.mp h1
  have hq' : q = q' := funext fun i => Subtype.ext (Sum.inl.inj (congrFun hq i))
  subst hq'
  obtain ⟨hc, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  subst hc
  obtain ⟨hS, h4⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h3)
  subst hS
  have h5 := (Prod.mk.inj (eq_of_heq h4)).1
  subst h5
  rfl

/-- The regular length of a native field history: the regular length of its tuple history if it is
the image of a small-pattern tuple history, and undefined otherwise. -/
@[expose] noncomputable def uvNativeFieldHistoryLength {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) {k : ℕ}
    (h : UVNativeFieldHistory T k) : Option ℝ :=
  if hh : ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h then
    some (hh.choose.2.val.regularLength D hT hh.choose.1)
  else none

/-- On the image of the carrier the length is the regular length of the tuple history. -/
theorem uvNativeFieldHistoryLength_toField {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {k : ℕ} (j : UVSmallTupleCarrier D T k) :
    uvNativeFieldHistoryLength D hT (uvSmallTupleToField j) =
      some (j.2.val.regularLength D hT j.1) := by
  have hex : ∃ j' : UVSmallTupleCarrier D T k, uvSmallTupleToField j' = uvSmallTupleToField j :=
    ⟨j, rfl⟩
  have hj : hex.choose = j := uvSmallTupleToField_injective hex.choose_spec
  have key : ∀ j' : UVSmallTupleCarrier D T k, j' = j →
      (some (j'.2.val.regularLength D hT j'.1) : Option ℝ) =
        some (j.2.val.regularLength D hT j.1) := by
    intro j' hj'
    subst hj'
    rfl
  unfold uvNativeFieldHistoryLength
  simp only [hex, ↓reduceDIte]
  exact key _ hj

/-- A history of defined length is the image of a small-pattern tuple history. -/
theorem uvNativeFieldHistoryLength_isSome {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {k : ℕ} (h : UVNativeFieldHistory T k) {L : ℝ}
    (hL : uvNativeFieldHistoryLength D hT h = some L) :
    ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h := by
  unfold uvNativeFieldHistoryLength at hL
  by_cases hh : ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h
  · exact hh
  · simp only [hh, ↓reduceDIte] at hL
    exact absurd hL (by simp)

/-- **Domination of a long sum by the carrier.** If `φ` is an injection of `C` into the finite set
`H` whose range contains every long element of the mask, the modulus of the sum of `row` over the
long elements of the mask is at most the sum over `C` of the moduli of the long rows. -/
theorem uv_long_sum_enorm_le {H C : Type*} [Fintype H] (φ : C → H) (hφ : Function.Injective φ)
    (mask : Finset H) (long : H → Prop) [DecidablePred long]
    (hlong : ∀ h ∈ mask, long h → ∃ j, φ j = h) (row : H → ℂ) :
    ‖∑ h ∈ mask, if long h then row h else 0‖ₑ ≤
      ∑' j : C, if long (φ j) then ‖row (φ j)‖ₑ else 0 := by
  let f : H → ℝ≥0∞ := fun h => if h ∈ mask then (if long h then ‖row h‖ₑ else 0) else 0
  have hsupp : Function.support f ⊆ Set.range φ := by
    intro h hh
    by_cases hm : h ∈ mask
    · by_cases hl : long h
      · obtain ⟨j, hj⟩ := hlong h hm hl
        exact ⟨j, hj⟩
      · exact absurd (by simp [f, hm, hl]) hh
    · exact absurd (by simp [f, hm]) hh
  calc ‖∑ h ∈ mask, if long h then row h else 0‖ₑ
      ≤ ∑ h ∈ mask, ‖if long h then row h else 0‖ₑ := enorm_sum_le _ _
    _ = ∑ h : H, f h := by
        simp only [f]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hl : long h <;> simp [hl]
    _ = ∑' h : H, f h := (tsum_fintype f).symm
    _ = ∑' j : C, f (φ j) := (hφ.tsum_eq hsupp).symm
    _ ≤ ∑' j : C, if long (φ j) then ‖row (φ j)‖ₑ else 0 := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hm : φ j ∈ mask <;> by_cases hl : long (φ j) <;> simp [f, hm, hl]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
