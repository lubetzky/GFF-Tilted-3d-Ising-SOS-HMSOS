-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedSourceFibers
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # Resolving the source polynomial of a unary bare top child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondPreparedBarePointCoefficients_eq_zero_of_degree_ne
    (a z : ℝ) (m : ℕ) (e : BareEndpoint) (h : e.degree ≠ m) :
    secondTreeWordsPointCoefficients m ((e.words a 0).flatMap (prepareWord z)) = 0 := by
  classical
  unfold secondTreeWordsPointCoefficients
  simp only [BareEndpoint.words, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hv
  have hdegree : M.1 = e.degree := prepareWord_mem_degree hM
  rw [dite_eq_right (fun h' => h (hdegree.symm.trans h'))]

/-- For a unary top child the fixed source fibre collects its bare
carry and its fast contraction. Both are expanded about the same
original endpoint. -/
theorem secondPrintedUnaryChildSourcePointCoefficients_eq (a w z : ℝ) (m : ℕ)
    (endpoints : Fin 1 → BareEndpoint) (p : ShellTree.Positions 0 ⟨0, endpoints⟩) :
    secondPrintedSourcePointCoefficients a w z m ⟨.inr ⟨0, endpoints⟩, p⟩ =
      secondResolvedTopChildPointCoefficients a z m endpoints p := by
  classical
  let child : SecondPrintedChildDatum := ⟨.inr ⟨0, endpoints⟩, p⟩
  let I := SecondPrintedChildSource m child
  let A := {t : SecondBareRemainderIndex m // secondCompletePrintedChildDatum m (.inl t) = child}
  let K := {t : SecondInheritedRemainderIndex m //
    secondCompletePrintedChildDatum m (.inr (.inl t)) = child}
  let E₀ := secondPrintedTopFastSourceEquiv m endpoints p
  letI hK : Fintype K := Fintype.ofEquiv (SecondPrintedTopFastChoice m endpoints) E₀
  letI hFinite : Finite I := secondPrintedChildSource_finite m child
  letI hI : Fintype I := Fintype.ofFinite I
  let E : A ⊕ K ≃ I := Equiv.ofBijective
    (fun t => match t with
      | .inl t => ⟨.inl t.val, t.property⟩
      | .inr t => ⟨.inr (.inl t.val), t.property⟩) (by
    constructor
    · intro t u h
      cases t <;> cases u
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      · have hh := congrArg Subtype.val h
        cases hh
      · have hh := congrArg Subtype.val h
        cases hh
      · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))
    · rintro ⟨src, h⟩
      rcases src with src | src | src
      · exact ⟨.inl ⟨src, h⟩, rfl⟩
      · exact ⟨.inr ⟨src, h⟩, rfl⟩
      · have hh := congrArg (fun p : SecondPrintedChildDatum => p.1) h
        cases hh)
  let G (t : SecondCompleteChildIndex m) : SecondChildPointWords m :=
    Finsupp.single (secondCompletePrintedChildWord m t) (secondCompletePrintedChildCoefficient a w z m t)
  change (∑ t : I, G t.val) = _
  calc
    _ = (∑ t : A, G (.inl t.val)) + ∑ t : K, G (.inr (.inl t.val)) := by
      calc
        _ = ∑ t : A ⊕ K, G (E t).val :=
          (Fintype.sum_equiv E (fun t => G (E t).val) (fun t => G t.val) (fun _ => rfl)).symm
        _ = _ := Fintype.sum_sum_type (fun t : A ⊕ K => G (E t).val)
    _ = _ := by
      have hf := secondPrintedTopFastPointSum_eq a w z m endpoints p
      rw [show (∑ t : K, G (.inr (.inl t.val))) = _ from hf]
      simp only [secondResolvedTopChildPointCoefficients, ite_true]
      apply congrArg (· + _)
      by_cases hm : (endpoints 0).degree = m
      · obtain ⟨b, hb⟩ := (secondBareEndpoint_bijective m).surjective ⟨endpoints 0, hm⟩
        have he : (secondBareEndpoint m b).val = endpoints 0 := congrArg Subtype.val hb
        have hShape : (fun _ : Fin 1 => (secondBareEndpoint m b).val) = endpoints := by
          funext i
          rw [Fin.eq_zero i]
          exact he
        let pp : ShellTree.Positions 0 ⟨0, endpoints⟩ := ((), fun i => Fin.elim0 i)
        have hp : p = pp := by
          apply Prod.ext
          · exact Subsingleton.elim _ _
          · funext i
            exact Fin.elim0 i
        have hchild : child =
            (⟨.inr ⟨0, fun _ => (secondBareEndpoint m b).val⟩, ((), fun i => Fin.elim0 i)⟩ :
              SecondPrintedChildDatum) := by
          change (⟨.inr ⟨0, endpoints⟩, p⟩ : SecondPrintedChildDatum) = _
          rw [hp]
          exact (congrArg (fun e : Fin 1 → BareEndpoint =>
            (⟨.inr ⟨0, e⟩, ((), fun i => Fin.elim0 i)⟩ : SecondPrintedChildDatum)) hShape).symm
        let EA : ((Fin (2 * (m + 1)) → Fin 4) × Fin (secondRemainderTermCount m)) ≃ A :=
          (secondPrintedBareCarrySourceEquiv m b).trans (Equiv.subtypeEquivRight (fun t => by
            change secondCompletePrintedChildDatum m (.inl t) = _ ↔
              secondCompletePrintedChildDatum m (.inl t) = child
            rw [hchild]))
        have hs : (∑ t : A, G (.inl t.val)) =
            ∑ t : (Fin (2 * (m + 1)) → Fin 4) × Fin (secondRemainderTermCount m), G (.inl ((b, t.1), t.2)) :=
          (Fintype.sum_equiv EA _ _ (fun _ => rfl)).symm
        rw [hs, Fintype.sum_prod_type, ← he, secondPreparedBarePointCoefficients_eq]
      · have hempty : IsEmpty A := ⟨fun t => by
          have hh : (⟨0, fun _ => (secondBareEndpoint m t.val.1.1).val⟩ : ShellTree 0) =
              ⟨0, endpoints⟩ :=
            Sum.inr.inj (congrArg (fun p : SecondPrintedChildDatum => p.1) t.property)
          have he : (secondBareEndpoint m t.val.1.1).val = endpoints 0 :=
            congrArg (fun t : ShellTree 0 => t.2 0) hh
          exact hm ((congrArg BareEndpoint.degree he).symm.trans (secondBareEndpoint m t.val.1.1).property)⟩
        letI hEmpty : IsEmpty A := hempty
        rw [Finset.univ_eq_empty, Finset.sum_empty,
          secondPreparedBarePointCoefficients_eq_zero_of_degree_ne a z m _ hm]

/-- The actual signed child polynomial furnished by the printed
preparation has the complete resolved source coefficients at the same
internal placement. -/
theorem secondResolvedChildPointCoefficients_eq_source (a w z : ℝ) (m : ℕ)
    (child : SecondPrintedChildDatum) :
    secondResolvedChildPointCoefficients a w z m child.1 child.2 =
      secondPrintedSourcePointCoefficients a w z m child := by
  obtain ⟨c, p⟩ := child
  rcases c with u | ⟨s, endpoints⟩
  · obtain ⟨⟩ := u
    obtain ⟨⟩ := p
    exact (secondPrintedLocalSourcePointCoefficients_eq a w z m).symm
  · cases s with
    | zero => exact (secondPrintedUnaryChildSourcePointCoefficients_eq a w z m endpoints p).symm
    | succ s => exact (secondPrintedBranchingChildSourcePointCoefficients_eq a w z m endpoints p).symm

end TiltedIsing.Impl.Reference.GMT17Printed
