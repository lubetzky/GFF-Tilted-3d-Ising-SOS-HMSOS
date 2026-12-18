-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedCarryPoints
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedBranchCoordinates
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import Mathlib.Tactic

/-! # Finite child-source choices at one printed placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Resolved choices of a single child at a specified printed datum. -/
abbrev SecondPrintedChildSource (m : ℕ) (child : SecondPrintedChildDatum) :=
  {t : SecondCompleteChildIndex m // secondCompletePrintedChildDatum m t = child}

/-- The carry, inherited contraction, and local endpoint retain
different indices within the same fixed child placement. -/
def secondPrintedChildSourceEquiv (m : ℕ) (child : SecondPrintedChildDatum) :
    SecondPrintedChildSource m child ≃
      {t : SecondBareRemainderIndex m // secondCompletePrintedChildDatum m (.inl t) = child} ⊕
      ({t : SecondInheritedRemainderIndex m //
          secondCompletePrintedChildDatum m (.inr (.inl t)) = child} ⊕
        {t : PLift (m = 1) // secondCompletePrintedChildDatum m (.inr (.inr t)) = child}) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum)

/-- Finite signed fast choices at a fixed top-tree placement. -/
abbrev SecondPrintedTopFastChoice {s : ℕ} (m : ℕ) (endpoints : Fin (s + 1) → BareEndpoint) :=
  ((Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree)) ×
    (PlaneSlot (fun i => (endpoints i).degree) → Fin 4)) × Fin (secondRemainderTermCount m)

/-- Reinstate the fixed tree and placement on a retained-slot choice. -/
def secondPrintedFastChoiceIndex {s : ℕ} {m : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) (t : SecondPrintedTopFastChoice m endpoints) :
    SecondInheritedRemainderIndex m :=
  (⟨⟨s, endpoints⟩, t.1.1, t.1.2, topPlacementEquiv endpoints p⟩, t.2)

/-- At a fixed inherited placement, the fast source choices are exactly
the finite choices of its retained embedding, original colors and
remainder coefficient. -/
def secondPrintedTopFastSourceEquiv {s : ℕ} (m : ℕ) (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    SecondPrintedTopFastChoice m endpoints ≃
      {t : SecondInheritedRemainderIndex m //
        secondCompletePrintedChildDatum m (.inr (.inl t)) = ⟨.inr ⟨s, endpoints⟩, p⟩} where
  toFun t := ⟨secondPrintedFastChoiceIndex endpoints p t, by
    apply Sigma.ext rfl
    exact heq_of_eq ((topPlacementEquiv endpoints).symm_apply_apply p)⟩
  invFun t := by
    obtain ⟨⟨⟨τ, e, c, x⟩, j⟩, ht⟩ := t
    have hτ : τ = (⟨s, endpoints⟩ : ShellTree 0) :=
      Sum.inr.inj (congrArg Sigma.fst ht)
    subst τ
    exact ((e, c), j)
  left_inv t := by obtain ⟨⟨e, c⟩, j⟩ := t; rfl
  right_inv t := by
    obtain ⟨⟨⟨τ, e, c, x⟩, j⟩, ht⟩ := t
    have hτ : τ = (⟨s, endpoints⟩ : ShellTree 0) :=
      Sum.inr.inj (congrArg Sigma.fst ht)
    subst τ
    have hx : (topPlacementEquiv endpoints).symm x = p := eq_of_heq (Sigma.mk.inj ht).2
    apply Subtype.ext
    change secondPrintedFastChoiceIndex endpoints p ((e, c), j) =
      (⟨⟨s, endpoints⟩, e, c, x⟩, j)
    have hp : topPlacementEquiv endpoints p = x :=
      (congrArg (topPlacementEquiv endpoints) hx).symm.trans
        ((topPlacementEquiv endpoints).apply_symm_apply x)
    simp only [secondPrintedFastChoiceIndex, hp]

/-- All resolved child choices at a fixed internal placement have
finite multiplicity at each child degree. -/
theorem secondPrintedChildSource_finite (m : ℕ) (child : SecondPrintedChildDatum) :
    Finite (SecondPrintedChildSource m child) := by
  classical
  let A := {t : SecondBareRemainderIndex m // secondCompletePrintedChildDatum m (.inl t) = child}
  let B := {t : SecondInheritedRemainderIndex m //
      secondCompletePrintedChildDatum m (.inr (.inl t)) = child}
  let C := {t : PLift (m = 1) // secondCompletePrintedChildDatum m (.inr (.inr t)) = child}
  have hB : Finite B := by
    obtain ⟨child, p⟩ := child
    cases child with
    | inl u =>
      letI hEmpty : IsEmpty B := ⟨fun t => by
        have ht : (Sum.inr t.val.1.1 : Unit ⊕ ShellTree 0) = .inl u :=
          congrArg (fun b : SecondPrintedChildDatum => b.1) t.property
        cases ht⟩
      infer_instance
    | inr τ =>
      obtain ⟨s, endpoints⟩ := τ
      exact Finite.of_injective (secondPrintedTopFastSourceEquiv m endpoints p).symm
        (secondPrintedTopFastSourceEquiv m endpoints p).symm.injective
  letI hFiniteB : Finite B := hB
  exact Finite.of_injective (secondPrintedChildSourceEquiv m child)
    (secondPrintedChildSourceEquiv m child).injective

/-- The finite point polynomial indexed by the resolved choices whose
printed child and internal placement equal the prescribed datum. -/
noncomputable def secondPrintedSourcePointCoefficients (a w z : ℝ) (m : ℕ)
    (child : SecondPrintedChildDatum) : SecondChildPointWords m :=
  letI hFinite := secondPrintedChildSource_finite m child
  letI hFintype := Fintype.ofFinite (SecondPrintedChildSource m child)
  ∑ src : SecondPrintedChildSource m child,
    Finsupp.single (secondCompletePrintedChildWord m src.val)
      (secondCompletePrintedChildCoefficient a w z m src.val)

/-- The part of a branching placement fibre with prescribed child
degrees sums over the joint parent translations to the fixed-degree
multilinear test on its source point polynomials. -/
theorem secondPrintedBranchDegreeFiber_hasSum (a w z : ℝ) {n d : ℕ}
    (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (degree : Fin (n + 2) → ℕ) (child : Fin (n + 2) → SecondPrintedChildDatum)
    (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun x : Fin (n + 1) → Position =>
      ∑' t : ((Fin (2 * (d + 1)) ↪ PlaneSlot degree) ×
          (∀ i, SecondPrintedChildSource (degree i) (child i))),
        let A := secondCompleteRelativeOfPrinted t.1 x (fun i => (t.2 i).val)
        torusPairing q (secondCompletePrintedSymbol a w z A q.color))
      (((n + 2).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
        (fun i => secondPrintedSourcePointCoefficients a w z (degree i) (child i))) := by
  classical
  let I (i : Fin (n + 2)) := SecondPrintedChildSource (degree i) (child i)
  letI hfin (i : Fin (n + 2)) : Finite (I i) := secondPrintedChildSource_finite (degree i) (child i)
  letI hF (i : Fin (n + 2)) : Fintype (I i) := Fintype.ofFinite (I i)
  let C : ℂ := ((n + 2).factorial : ℂ)⁻¹
  let u (i : Fin (n + 2)) (t : I i) := secondCompletePrintedChildWord (degree i) t.val
  let weight (i : Fin (n + 2)) (t : I i) := secondCompletePrintedChildCoefficient a w z (degree i) t.val
  let K := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let G (x : Fin (n + 1) → Position) (t : ∀ i, I i) (e : K) :=
    torusPairing q (parentOrderedSymbol (dressedLine 1 z)
      (fun b => planeFieldAt (secondParentPlacedLegs (fun a => u a.1 (t a.1) a.2) x b)) e q.color)
  let phase (x : Fin (n + 1) → Position) (t : ∀ i, I i) :=
    ∏ i, ∏ j, fermiPhase (u i (t i) j).2 (Fin.cases 0 x i)
  have H := (secondParentJointChildTest_hasSum_of_indexed_words z hD hZ q u weight).mul_left C
  refine H.congr_fun fun x => ?_
  rw [tsum_fintype]
  let F (e : K) (t : ∀ i, I i) :=
    torusPairing q (secondCompletePrintedSymbol a w z
      (secondCompleteRelativeOfPrinted e x (fun i => (t i).val)) q.color)
  change (∑ t : K × (∀ i, I i), F t.1 t.2) =
    C * ∑ t : ∀ i, I i, (∏ i, weight i (t i)) * (phase x t * ∑ e : K, G x t e)
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∑ e : K, F e t) = _
  rw [← mul_assoc (∏ i, weight i (t i)) (phase x t), ← mul_assoc C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsym := funext (secondCompletePrintedSymbol_of_relativeOfPrinted a w z e x
    (fun i => (t i).val) q.color)
  unfold F
  rw [hsym]
  let h (b : PlaneSlot degree) := planeFieldAt
    (secondParentPlacedLegs (fun a => u a.1 (t a.1) a.2) x b)
  let W (i : Fin (n + 2)) := ∏ j, fermiPhase (u i (t i) j).2 (Fin.cases 0 x i)
  let R := parentOrderedSymbol (dressedLine 1 z) h e q.color
  let D := C * ∏ i, weight i (t i) * W i
  change torusPairing q (fun k => D * R k) = C * ((∏ i, weight i (t i)) * phase x t) * G x t e
  calc
    _ = D * G x t e := torusPairing_const_mul q D R
    _ = _ := by simp only [D, Finset.prod_mul_distrib]; rfl

/-- The ordered fast part of an inherited child at a fixed printed
placement is precisely the sum over its inherited source fibre. -/
theorem secondPrintedTopFastPointSum_eq {s : ℕ} (a w z : ℝ) (m : ℕ)
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let I := {t : SecondInheritedRemainderIndex m //
      secondCompletePrintedChildDatum m (.inr (.inl t)) = ⟨.inr ⟨s, endpoints⟩, p⟩}
    letI hI : Fintype I := Fintype.ofEquiv (SecondPrintedTopFastChoice m endpoints)
      (secondPrintedTopFastSourceEquiv m endpoints p)
    (∑ t : I,
      let src : SecondCompleteChildIndex m := .inr (.inl t.val)
      Finsupp.single (secondCompletePrintedChildWord m src)
        (secondCompletePrintedChildCoefficient a w z m src)) =
      ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
        ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
          let t := topPlacementEquiv endpoints p
          let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, c, t⟩
          let u := (topContourPlacementDatum endpoints U.2).1.val
          let δ := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
          let W := translateResolvedWord u δ
          ∑ j : Fin (secondRemainderTermCount m),
            Finsupp.single (secondRemainderTermWord m W j)
              (rescaleEven z m * (topPlacedCoefficient a U * (∏ i, fermiPhase (u i).2 δ)) *
                secondRemainderTermWeight m W j) := by
  intro I
  let E := secondPrintedTopFastSourceEquiv m endpoints p
  letI hI : Fintype I := Fintype.ofEquiv (SecondPrintedTopFastChoice m endpoints) E
  let B (t : I) : SecondChildPointWords m :=
    let src : SecondCompleteChildIndex m := .inr (.inl t.val)
    Finsupp.single (secondCompletePrintedChildWord m src) (secondCompletePrintedChildCoefficient a w z m src)
  change (∑ t : I, B t) = _
  calc
    _ = ∑ t : SecondPrintedTopFastChoice m endpoints, B (E t) :=
      (Fintype.sum_equiv E (fun t => B (E t)) B (fun _ => rfl)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      exact (secondResolvedInheritedPoint_single_eq_printed a w z m
        (secondPrintedFastChoiceIndex endpoints p ((e, c), j))).symm

/-- The local quartic's only source in the resolved child family is
the normalized onsite endpoint. -/
theorem secondPrintedLocalSourcePointCoefficients_eq (a w z : ℝ) (m : ℕ) :
    secondPrintedSourcePointCoefficients a w z m ⟨.inl (), ()⟩ =
      secondTreeWordsPointCoefficients m (localWord w 0) := by
  classical
  let child : SecondPrintedChildDatum := ⟨.inl (), ()⟩
  let I := SecondPrintedChildSource m child
  letI hFinite : Finite I := secondPrintedChildSource_finite m child
  letI hFintype : Fintype I := Fintype.ofFinite I
  let E : PLift (m = 1) ≃ I := Equiv.ofBijective
    (fun t => ⟨.inr (.inr t), rfl⟩) (by
      constructor
      · intro _ _ _
        exact Subsingleton.elim _ _
      · rintro ⟨src, h⟩
        rcases src with src | src | src
        · have hh := congrArg (fun p : SecondPrintedChildDatum => p.1) h
          cases hh
        · have hh := congrArg (fun p : SecondPrintedChildDatum => p.1) h
          cases hh
        · exact ⟨src, rfl⟩)
  let G (t : SecondCompleteChildIndex m) : SecondChildPointWords m :=
    Finsupp.single (secondCompletePrintedChildWord m t) (secondCompletePrintedChildCoefficient a w z m t)
  change (∑ t : I, G t.val) = _
  rw [secondLocalPointCoefficients_eq a w z]
  exact (Fintype.sum_equiv E (fun t => G (.inr (.inr t))) (fun t => G t.val) (fun _ => rfl)).symm

/-- At a unary bare top endpoint of the appropriate degree, the carry
choices in a fixed printed fibre retain exactly the colors and the
remainder index. -/
noncomputable def secondPrintedBareCarrySourceEquiv (m : ℕ) (b : Fin (secondBareEndpointCount m)) :
    ((Fin (2 * (m + 1)) → Fin 4) × Fin (secondRemainderTermCount m)) ≃
      {t : SecondBareRemainderIndex m // secondCompletePrintedChildDatum m (.inl t) =
        ⟨.inr ⟨0, fun _ => (secondBareEndpoint m b).val⟩, ((), fun i => Fin.elim0 i)⟩} := by
  refine Equiv.ofBijective (fun t => ⟨((b, t.1), t.2), rfl⟩) ⟨?_, ?_⟩
  · intro t u h
    have hh := congrArg Subtype.val h
    exact Prod.ext (congrArg (fun x : SecondBareRemainderIndex m => x.1.2) hh)
      (congrArg (fun x : SecondBareRemainderIndex m => x.2) hh)
  · rintro ⟨⟨⟨b', c⟩, j⟩, h⟩
    have hh : (⟨0, fun _ => (secondBareEndpoint m b').val⟩ : ShellTree 0) =
        ⟨0, fun _ => (secondBareEndpoint m b).val⟩ :=
      Sum.inr.inj (congrArg (fun p : SecondPrintedChildDatum => p.1) h)
    have hb : b' = b := (secondBareEndpoint_bijective m).injective
      (Subtype.ext (congrArg (fun t : ShellTree 0 => t.2 0) hh))
    subst b'
    exact ⟨(c, j), rfl⟩

/-- When the top child itself branches, the ordered fast terms exhaust
its fixed printed source fibre. -/
theorem secondPrintedBranchingChildSourcePointCoefficients_eq {s : ℕ} (a w z : ℝ) (m : ℕ)
    (endpoints : Fin (s + 2) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s + 1, endpoints⟩) :
    secondPrintedSourcePointCoefficients a w z m ⟨.inr ⟨s + 1, endpoints⟩, p⟩ =
      secondResolvedTopChildPointCoefficients a z m endpoints p := by
  classical
  let child : SecondPrintedChildDatum := ⟨.inr ⟨s + 1, endpoints⟩, p⟩
  let I := SecondPrintedChildSource m child
  let K := {t : SecondInheritedRemainderIndex m //
    secondCompletePrintedChildDatum m (.inr (.inl t)) = child}
  let E₀ := secondPrintedTopFastSourceEquiv m endpoints p
  letI hK : Fintype K := Fintype.ofEquiv (SecondPrintedTopFastChoice m endpoints) E₀
  letI hFinite : Finite I := secondPrintedChildSource_finite m child
  letI hI : Fintype I := Fintype.ofFinite I
  let E : K ≃ I := Equiv.ofBijective (fun t => ⟨.inr (.inl t.val), t.property⟩) (by
    constructor
    · intro t u h
      exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))
    · rintro ⟨src, h⟩
      rcases src with src | src | src
      · have hh : (⟨0, fun _ => (secondBareEndpoint m src.1.1).val⟩ : ShellTree 0) =
            ⟨s + 1, endpoints⟩ := Sum.inr.inj (congrArg (fun p : SecondPrintedChildDatum => p.1) h)
        exact (Nat.noConfusion (congrArg Sigma.fst hh))
      · exact ⟨⟨src, h⟩, rfl⟩
      · have hh := congrArg (fun p : SecondPrintedChildDatum => p.1) h
        cases hh)
  let G (t : SecondCompleteChildIndex m) : SecondChildPointWords m :=
    Finsupp.single (secondCompletePrintedChildWord m t) (secondCompletePrintedChildCoefficient a w z m t)
  change (∑ t : I, G t.val) = _
  have hs : (∑ t : I, G t.val) = ∑ t : K, G (.inr (.inl t.val)) :=
    (Fintype.sum_equiv E (fun t => G (.inr (.inl t.val))) (fun t => G t.val) (fun _ => rfl)).symm
  rw [hs]
  have hf := secondPrintedTopFastPointSum_eq a w z m endpoints p
  simpa only [secondResolvedTopChildPointCoefficients, Nat.succ_ne_zero, ite_false, List.flatMap_nil,
    secondTreeWordsPointCoefficients, List.map_nil, List.sum_nil, zero_add] using hf

end TiltedIsing.Impl.Reference.GMT17Printed
