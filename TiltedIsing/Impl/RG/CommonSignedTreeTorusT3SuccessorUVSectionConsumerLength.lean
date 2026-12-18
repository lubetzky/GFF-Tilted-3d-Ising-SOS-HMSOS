-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthBinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
import Mathlib.Tactic

/-! # The consumer length on the nonzero native carrier

For a word of degree `n + 2`, the section length is the regular length plus the
distance of the emitter sent to receiver zero and one. Off that degree the
native row vanishes, so the carrier length records the same cut using the
fallback slot without changing any nonzero row. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The section length on the positive-degree small-pattern carrier at the slot pinned to zero.
The fallback slot is used only when its row degree does not match the word degree. -/
@[expose] noncomputable def uvSectionConsumerCarrierLength
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (h : UVNativeFieldHistory T k) : Option ℝ :=
  if hh : ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h then
    some (hh.choose.2.val.regularLength D hT hh.choose.1 +
      uvSectionEmitterDistance T root
        (hh.choose.2.val.emitter (uvSlotOfDegree n i hh.choose)).2 + 1)
  else none

/-- On each tuple in the carrier the extended section length has the consumer's
`regularLength + emitterDistance + 1` form, including when the degree fallback is selected. -/
theorem uvSectionConsumerCarrierLength_toField
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (j : UVSmallTupleCarrier D T k) :
    uvSectionConsumerCarrierLength D hT root i (uvSmallTupleToField j) =
      some (j.2.val.regularLength D hT j.1 +
        uvSectionEmitterDistance T root
          (j.2.val.emitter (uvSlotOfDegree n i j)).2 + 1) := by
  classical
  unfold uvSectionConsumerCarrierLength
  have hh : ∃ j' : UVSmallTupleCarrier D T k, uvSmallTupleToField j' = uvSmallTupleToField j :=
    ⟨j, rfl⟩
  rw [dite_eq_left hh]
  have hj : hh.choose = j := uvSmallTupleToField_injective hh.choose_spec
  rw [hj]

/-- A defined consumer carrier length comes from an actual small-pattern tuple history. -/
theorem uvSectionConsumerCarrierLength_dom
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (h : UVNativeFieldHistory T k) {L : ℝ}
    (hL : uvSectionConsumerCarrierLength D hT root i h = some L) :
    ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h := by
  classical
  unfold uvSectionConsumerCarrierLength at hL
  by_cases hh : ∃ j : UVSmallTupleCarrier D T k, uvSmallTupleToField j = h
  · exact hh
  · simp [hh] at hL

/-- The long-cut predicate for the consumer carrier length is exactly the
`regularLength + emitterDistance + 1` predicate required by the generalized Markov step. -/
theorem uvSectionConsumerCarrierLength_cut_iff
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (R : ℝ) (j : UVSmallTupleCarrier D T k) :
    (uvSectionConsumerCarrierLength D hT root i (uvSmallTupleToField j)).any
      (fun L => decide (R ≤ L)) = true ↔
      R ≤ j.2.val.regularLength D hT j.1 +
        uvSectionEmitterDistance T root
          (j.2.val.emitter (uvSlotOfDegree n i j)).2 + 1 := by
  rw [uvSectionConsumerCarrierLength_toField]
  simp only [Option.any_some, decide_eq_true_eq]

/-- On the matching-degree carrier, the literal section length agrees with the
consumer carrier length when `sigma` sends the selected slot to receiver zero. -/
theorem uvSectionFieldLength_eq_consumerCarrierLength_of_pin
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2)))
    (j : UVSmallTupleCarrier D T k) (hdeg : j.2.val.degree = n + 2)
    (hpin : σ i = 0) :
    uvSectionFieldLength D hT root σ (uvSmallTupleToField j) =
      uvSectionConsumerCarrierLength D hT root i (uvSmallTupleToField j) := by
  have hdeg' : n + 2 = j.2.val.degree := hdeg.symm
  have hslot : (uvSlotOfDegree n i j).val = i.val := uvSlotOfDegree_val i j hdeg
  have hcast : Fin.cast hdeg'.symm (uvSlotOfDegree n i j) = i := Fin.ext hslot
  have hroot : (σ (Fin.cast hdeg'.symm (uvSlotOfDegree n i j))).val = 0 := by
    rw [hcast]
    exact congrArg Fin.val hpin
  have hlength := uvSectionFieldLength_eq_regularLength_add_emitterDistance
    hT root j.1 j.2.val σ (uvSlotOfDegree n i j) hdeg' hroot
  have hfield : uvSmallTupleToField j = uvFieldHistoryOfTree j.2.val := rfl
  calc
    uvSectionFieldLength D hT root σ (uvSmallTupleToField j) =
        uvSectionFieldLength D hT root σ (uvFieldHistoryOfTree j.2.val) := by rw [hfield]
    _ = some (j.2.val.regularLength D hT j.1 +
        uvSectionEmitterDistance T root (j.2.val.emitter (uvSlotOfDegree n i j)).2 + 1) := hlength
    _ = uvSectionConsumerCarrierLength D hT root i (uvSmallTupleToField j) :=
      (uvSectionConsumerCarrierLength_toField hT root i j).symm

/-- Replacing the literal section length by the unconditional consumer carrier length preserves
the whole native window: on matching degrees the lengths agree, and on mismatched degrees the row
is zero. `hdom` is the exact regular-carrier transport needed for every defined literal length. -/
theorem uvLongWindowGen_eq_of_sectionLength
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ F.tori) (root : HexCoord)
    {n : ℕ} (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2))) (hpin : σ i = 0)
    (β : ℝ) (ξ : Ξ) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k' : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (R : ℝ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[T])
    (hdom : ∀ h : UVNativeFieldHistory T k', ∀ L,
      uvSectionFieldLength F hT root σ h = some L →
        physicalT3OuterEmittedDegree h.val = n + 2 →
          ∃ j : UVSmallTupleCarrier F T k', uvSmallTupleToField j = h) :
    uvLongWindowGen F β ξ hT G S O ix cut r k' V
        (fun h => uvSectionFieldLength F hT root σ h) R (n + 2) α x =
      uvLongWindowGen F β ξ hT G S O ix cut r k' V
        (uvSectionConsumerCarrierLength F hT root i) R (n + 2) α x := by
  classical
  unfold uvLongWindowGen
  letI : Fintype (UVNativeFieldHistory T k') := by
    unfold UVNativeFieldHistory PhysicalTorusOuterHistory
    infer_instance
  refine Finset.sum_congr rfl ?_
  intro h hh
  by_cases hdegree : physicalT3OuterEmittedDegree h.val = n + 2
  · by_cases hsome : ∃ L, uvSectionFieldLength F hT root σ h = some L
    · obtain ⟨L, hL⟩ := hsome
      obtain ⟨j, hj⟩ := hdom h L hL hdegree
      subst h
      have hdeg : j.2.val.degree = n + 2 :=
        (uvSmallTupleToField_degree j).symm.trans hdegree
      have hLenEq := uvSectionFieldLength_eq_consumerCarrierLength_of_pin
        hT root i σ j hdeg hpin
      simp only [hLenEq]
    · have hnone : uvSectionFieldLength F hT root σ h = none := by
        cases hraw : uvSectionFieldLength F hT root σ h with
        | none => rfl
        | some L => exact False.elim (hsome ⟨L, hraw⟩)
      have hsynthetic : uvSectionConsumerCarrierLength F hT root i h = none := by
        unfold uvSectionConsumerCarrierLength
        by_cases hex : ∃ j : UVSmallTupleCarrier F T k', uvSmallTupleToField j = h
        · obtain ⟨j, hj⟩ := hex
          subst h
          have hsome' := uvSectionFieldLength_eq_regularLength F hT root σ j.1 j.2.val
          rw [← (show uvSmallTupleToField j = uvFieldHistoryOfTree j.2.val from rfl)] at hsome'
          rw [hnone] at hsome'
          cases hsome'
        · simp [hex]
      simp [hnone, hsynthetic]
  · have hne : n + 2 ≠ physicalT3OuterEmittedDegree h.val := fun he => hdegree he.symm
    have hrow := uvNativeFieldHistoryRow_eq_zero_of_ne F β ξ hT G S O ix cut r h hne α x
    simp [hrow]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
