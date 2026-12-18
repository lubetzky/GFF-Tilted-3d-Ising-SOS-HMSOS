-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowCarrier
import Mathlib.Tactic

/-! # The defined section length places positive-degree histories on the small carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

private theorem sigma_cast_pair_eq {α : Type*} {β : α → Type*} {a b : α}
    (h : a = b) (t : β b) :
    (⟨a, h.symm ▸ t⟩ : Σ x, β x) = ⟨b, t⟩ :=
  Sigma.ext h (eqRec_heq h.symm t)

private theorem uvSectionFieldLength_ownersSmall
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k d : ℕ} (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    {L : ℝ} (hL : uvSectionFieldLength D hT root σ h = some L) :
    ∀ i : Fin (k + 1), ∃ P : RGTorusPattern T, h.val.1 i = .inl P ∧
      (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := by
  let len (i : Fin (k + 1)) :=
    PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)
  have hall : ∀ i : Fin (k + 1), (len i).isSome := by
    unfold uvSectionFieldLength at hL
    dsimp only [len] at hL
    split_ifs at hL with hsome
    · exact hsome
  intro i
  cases hp : h.val.1 i with
  | inl P =>
    by_cases hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ)
    · exact ⟨P, rfl, hs⟩
    · have hnone : len i = none := by
        dsimp [len]
        rw [hp]
        simp [PhysicalT3Successor.uvNativeUnaryPrimitiveLength, hs]
      have hbad : (none : Option ℝ).isSome := by
        rw [← hnone]
        exact hall i
      simp at hbad
  | inr e =>
    have he : e.val ∈ Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge) := e.property
    simp at he

private theorem uvNativeFieldHistory_smallCarrier_of_smallInputs
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k d : ℕ} (h : UVNativeFieldHistory T k)
    (q : Fin (k + 1) → TorusFirstTreesSmallPattern D T)
    (hinputs : (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T])) = h.val.1)
    (hd : 0 < d) (hdegree : physicalT3OuterEmittedDegree h.val = d) :
    ∃ j : PhysicalT3Successor.UVSmallTupleCarrier D T k,
      PhysicalT3Successor.uvSmallTupleToField j = h := by
  let tree := uvFieldHistoryTree h
  let tree' : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T])) :=
    hinputs.symm ▸ tree
  have htreeDegree : tree.degree = d := (uvFieldHistoryTupleEquiv_degree h).trans hdegree
  have hpair := sigma_cast_pair_eq hinputs tree
  have htree'Degree : tree'.degree = d :=
    (congrArg (fun a : Σ P : Fin (k + 1) → TorusFirstTreesInput T J[T],
      UVNativeTupleHistory P => a.2.degree) hpair).trans htreeDegree
  let j : PhysicalT3Successor.UVSmallTupleCarrier D T k :=
    ⟨q, ⟨tree', by rw [htree'Degree]; exact hd⟩⟩
  refine ⟨j, ?_⟩
  have hpair' :
      uvFieldHistoryTupleEquiv T k (PhysicalT3Successor.uvSmallTupleToField j) =
        uvFieldHistoryTupleEquiv T k h := by
    calc
      uvFieldHistoryTupleEquiv T k (PhysicalT3Successor.uvSmallTupleToField j) =
          ⟨(fun i => .inl (q i).val), tree'⟩ := rfl
      _ = ⟨h.val.1, tree⟩ := hpair
      _ = uvFieldHistoryTupleEquiv T k h := rfl
  exact (uvFieldHistoryTupleEquiv T k).injective hpair'

/-- A positive-degree native field history with a defined section length is on
the small-pattern carrier used by the consumer window. -/
theorem uvSectionFieldLength_dom_of_positiveDegree
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k d : ℕ} (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (hdegree : physicalT3OuterEmittedDegree h.val = d) (hd : 0 < d)
    {L : ℝ} (hL : uvSectionFieldLength D hT root σ h = some L) :
    ∃ j : PhysicalT3Successor.UVSmallTupleCarrier D T k,
      PhysicalT3Successor.uvSmallTupleToField j = h := by
  have howner := uvSectionFieldLength_ownersSmall hT root σ h hL
  choose P hP hsmall using howner
  let q (i : Fin (k + 1)) : TorusFirstTreesSmallPattern D T := ⟨P i, hsmall i⟩
  have hinputs : (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T])) = h.val.1 := by
    funext i
    exact (hP i).symm
  exact uvNativeFieldHistory_smallCarrier_of_smallInputs h q hinputs hd hdegree

/-- At the consumer degree, every defined literal section length lies on the
small-pattern carrier. -/
theorem uvSectionFieldLength_dom_at_consumer_degree
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ (h : UVNativeFieldHistory T k) (L : ℝ),
      uvSectionFieldLength D hT root σ h = some L →
        physicalT3OuterEmittedDegree h.val = n + 2 →
          ∃ j : PhysicalT3Successor.UVSmallTupleCarrier D T k,
            PhysicalT3Successor.uvSmallTupleToField j = h := by
  intro h L hL hdegree
  exact uvSectionFieldLength_dom_of_positiveDegree hT root σ h hdegree (by omega) hL

/-- On the regular carrier at the matching consumer degree, the literal section
length has the consumer's `regularLength + e(x) + 1` cut. -/
theorem uvSectionFieldLength_hlen_at_consumer_degree
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {k n : ℕ} (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2)))
    (hpin : σ i = 0) (Rlong : ℝ) (j : PhysicalT3Successor.UVSmallTupleCarrier D T k)
    (hdegree : j.2.val.degree = n + 2) :
    (uvSectionFieldLength D hT root σ (PhysicalT3Successor.uvSmallTupleToField j)).any
        (fun L => decide (Rlong ≤ L)) = true ↔
      Rlong ≤ j.2.val.regularLength D hT j.1 +
        (PhysicalT3Successor.uvSectionEmitterDistance T root
          (j.2.val.emitter (PhysicalT3Successor.uvSlotOfDegree n i j)).2 + 1) := by
  rw [PhysicalT3Successor.uvSectionFieldLength_eq_consumerCarrierLength_of_pin
    hT root i σ j hdegree hpin]
  simpa only [add_assoc] using
    PhysicalT3Successor.uvSectionConsumerCarrierLength_cut_iff hT root i Rlong j

end TiltedIsing.Impl.RG.Packet3
