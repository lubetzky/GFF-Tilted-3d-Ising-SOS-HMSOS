-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength
import Mathlib.Tactic

/-! # Exceptional native section histories have an oversized ordinary owner -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped Classical

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

private theorem sectionPrimitive_not_isSome_iff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (p : TorusFirstTreesInput T J[T]) :
    ¬ (PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT p).isSome ↔
      ∃ P : RGTorusPattern T, p = .inl P ∧
        D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  cases p with
  | inl P =>
    by_cases hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ)
    · rw [PhysicalT3Successor.uvNativeUnaryPrimitiveLength, dite_eq_left hs]
      constructor
      · intro hn
        exact False.elim (hn rfl)
      · rintro ⟨Q, hPQ, hQ⟩
        cases Sum.inl.inj hPQ
        exact False.elim (not_le_of_gt hs hQ)
    · rw [PhysicalT3Successor.uvNativeUnaryPrimitiveLength, dite_eq_right hs]
      exact ⟨fun _ => ⟨P, rfl, le_of_not_gt hs⟩, fun _ hn => Bool.noConfusion hn⟩
  | inr e =>
    constructor
    · intro hn
      exact False.elim (hn rfl)
    · rintro ⟨P, h, _⟩
      cases h

private theorem sectionWindow_eq_none_iff
    {α β : Type*} (len : α → Option β) (x : β)
    [Decidable (∀ i, (len i).isSome)] :
    (if ∀ i, (len i).isSome then some x else none) = none ↔
      ∃ i, ¬ (len i).isSome := by
  classical
  by_cases h : ∀ i, (len i).isSome
  · simp only [ite_eq_left h, reduceCtorEq, false_iff]
    exact fun ⟨i, hi⟩ => hi (h i)
  · simp only [ite_eq_right h, true_iff]
    exact not_forall.mp h

/-- A section field history has no length exactly when one of its original
ordinary owners is outside the registered small-pattern domain. -/
theorem uvSectionFieldLength_eq_none_iff_exists_largeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k d : ℕ} (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) :
    uvSectionFieldLength D hT root σ h = none ↔
      ∃ (i : Fin (k + 1)) (P : RGTorusPattern T), h.val.1 i = .inl P ∧
        D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  let len (i : Fin (k + 1)) :=
    PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)
  have hlarge : (∃ i, ¬ (len i).isSome) ↔
      ∃ (i : Fin (k + 1)) (P : RGTorusPattern T), h.val.1 i = .inl P ∧
        D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) :=
    exists_congr fun i => sectionPrimitive_not_isSome_iff D hT (h.val.1 i)
  let total := (∑ i, (len i).getD 0) +
    (uvFieldHistoryTree h).selectedLength +
    uvSectionRootLegDisplacement T root σ h + 1
  have hclass : (if ∀ i, (len i).isSome then some total else none) = none ↔
      ∃ i, ¬ (len i).isSome := sectionWindow_eq_none_iff len total
  unfold uvSectionFieldLength
  dsimp only
  change (if ∀ i, (len i).isSome then some total else none) = none ↔ _
  exact hclass.trans hlarge

end TiltedIsing.Impl.RG.Packet3
