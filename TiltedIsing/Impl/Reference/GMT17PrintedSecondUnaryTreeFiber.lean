-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFiberResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFiberResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryPlacedExpansion
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryPlacedExpansion
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # The finite fibre at a unary printed parent placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private abbrev UnaryFiberSources (d m : ℕ) (c : SecondPrintedChildDatum) :=
  (Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)) × SecondPrintedChildSource m c

private abbrev inheritedDatum (τ : ShellTree 0) (p : τ.Positions 0) : SecondPrintedChildDatum :=
  ⟨.inr τ, p⟩

private def unaryFiberIndex {d m : ℕ} {τ : ShellTree 0} {p : τ.Positions 0}
    (t : UnaryFiberSources d m (inheritedDatum τ p)) : SecondCompleteRelativeIndex 0 d :=
  secondCompleteRelativeOfPrinted t.1 (fun i => Fin.elim0 i) (fun _ => t.2.val)

private theorem unaryFiberIndex_placement {d m : ℕ} {τ : ShellTree 0} {p : τ.Positions 0}
    (t : UnaryFiberSources d m (inheritedDatum τ p)) :
    secondCompletePrintedPlacement (unaryFiberIndex t) =
      some ⟨⟨(.inl τ : ShellTree 1), rfl⟩, p⟩ := by
  let f (c : SecondPrintedChildDatum) := secondPrintedUnaryPlacement c.1 c.2
  exact congrArg f t.2.property

private theorem unaryFiber_placement_child {d : ℕ} {τ : ShellTree 0} {p : τ.Positions 0}
    (A : SecondCompleteRelativeIndex 0 d)
    (h : secondCompletePrintedPlacement A = some ⟨⟨(.inl τ : ShellTree 1), rfl⟩, p⟩) :
    secondCompletePrintedChildDatum (A.1 0) (A.2.2.2 0) = inheritedDatum τ p := by
  let F (c : SecondPrintedChildDatum) := secondPrintedUnaryPlacement c.1 c.2
  have he (y : SecondPrintedChildDatum)
      (hy : F y = some ⟨⟨(.inl τ : ShellTree 1), rfl⟩, p⟩) : y = inheritedDatum τ p := by
    obtain ⟨y, v⟩ := y
    cases y with
    | inl u => cases hy
    | inr y =>
      have h₁ := Option.some.inj hy
      have h₂ : y = τ := Sum.inl.inj (congrArg (fun g : SecondPrintedParentPlacement 0 => g.1.val) h₁)
      subst y
      exact Sigma.ext rfl (Sigma.mk.inj h₁).2
  exact he _ h

private def unaryFiberEquiv (d : ℕ) (τ : ShellTree 0) (p : τ.Positions 0) :
    (Σ m, UnaryFiberSources d m (inheritedDatum τ p)) ≃
      {A : SecondCompleteRelativeIndex 0 d // secondCompletePrintedPlacement A =
        some ⟨⟨(.inl τ : ShellTree 1), rfl⟩, p⟩} where
  toFun t := ⟨unaryFiberIndex t.2, unaryFiberIndex_placement t.2⟩
  invFun A := by
    obtain ⟨⟨m, e, x, src⟩, h⟩ := A
    have hs := unaryFiber_placement_child ⟨m, e, x, src⟩ h
    have hm : m = fun _ => m 0 := funext fun i => congrArg m (Fin.eq_zero i)
    refine ⟨m 0, ?_⟩
    exact ⟨cast (congrArg (fun m => Fin (2 * (d + 1)) ↪ PlaneSlot m) hm) e, ⟨src 0, hs⟩⟩
  left_inv t := by
    obtain ⟨m, e, src⟩ := t
    rfl
  right_inv A := by
    obtain ⟨⟨m, e, x, src⟩, h⟩ := A
    obtain ⟨l, hm⟩ := (Equiv.funUnique (Fin 1) ℕ).symm.surjective m
    change (fun _ => l) = m at hm
    subst m
    apply Subtype.ext
    have ht : (fun _ : Fin 1 => src 0) = src :=
      funext fun i => congrArg src (Fin.eq_zero i).symm
    change (⟨fun _ => l, e, _, fun _ => src 0⟩ : SecondCompleteRelativeIndex 0 d) =
      ⟨fun _ => l, e, x, src⟩
    exact congrArg₂ (fun (y : Fin 0 → Position) t =>
      (⟨fun _ => l, e, y, t⟩ : SecondCompleteRelativeIndex 0 d)) (Subsingleton.elim _ _) ht

private theorem unaryFiberSymbol_eq {d m : ℕ} {τ : ShellTree 0} {p : τ.Positions 0}
    (a w z : ℝ) (t : UnaryFiberSources d m (inheritedDatum τ p))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    secondCompletePrintedSymbol a w z (unaryFiberIndex t) c k =
      secondCompletePrintedChildCoefficient a w z m t.2.val *
        parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (secondCompletePrintedChildWord m t.2.val b.2)) t.1 c k := by
  rw [unaryFiberIndex, secondCompletePrintedSymbol_of_relativeOfPrinted]
  have hh (γ : Fin 4) : fermiPhase γ 0 = 1 := by simp [fermiPhase, positionCharacter]
  have hc (i : Fin 1) :
      Fin.cases (motive := fun _ : Fin 1 => Position) 0 (fun j => Fin.elim0 j) i = 0 := by
    rw [Fin.eq_zero i, Fin.cases_zero]
  simp only [hc, hh, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, secondParentPlacedLegs, add_zero]

private theorem unaryFiberSymbols_sum_eq {d m : ℕ} {τ : ShellTree 0} {p : τ.Positions 0}
    (a w z : ℝ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (∑' t : UnaryFiberSources d m (inheritedDatum τ p),
        secondCompletePrintedSymbol a w z (unaryFiberIndex t) c k) =
      secondChildPointTestLinear
        (fun u => secondUnaryFastResponse z m c k (fun i => planeFieldAt (u i)))
        (secondPrintedSourcePointCoefficients a w z m (inheritedDatum τ p)) := by
  classical
  letI hFiniteSrc := secondPrintedChildSource_finite m (inheritedDatum τ p)
  letI hFintypeSrc := Fintype.ofFinite (SecondPrintedChildSource m (inheritedDatum τ p))
  rw [tsum_fintype]
  simp only [unaryFiberSymbol_eq, secondPrintedSourcePointCoefficients, map_sum,
    secondChildPointTestLinear_single, secondUnaryFastResponse_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_comm

private theorem unaryFiber_degree_lt {s m : ℕ} (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (t : SecondPrintedChildSource m (inheritedDatum ⟨s, endpoints⟩ p)) :
    m < ShellTree.valenceCap 0 ⟨s, endpoints⟩ := by
  rcases t with ⟨t, ht'⟩
  rcases t with t | t | t
  · have h : (⟨0, fun _ => (secondBareEndpoint m t.1.1).val⟩ : ShellTree 0) = ⟨s, endpoints⟩ :=
      Sum.inr.inj (congrArg Sigma.fst ht')
    rw [← h, ShellTree.valenceCap, Fin.sum_univ_one, (secondBareEndpoint m t.1.1).property]
    omega
  · obtain ⟨⟨⟨l, eps⟩, e, col, x⟩, j⟩ := t
    have h : (⟨l, eps⟩ : ShellTree 0) = ⟨s, endpoints⟩ :=
      Sum.inr.inj (congrArg Sigma.fst ht')
    have he := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin, PlaneSlot, Fintype.card_sigma] at he
    rw [← Finset.mul_sum] at he
    rw [← h, ShellTree.valenceCap]
    omega
  · have h := congrArg Sigma.fst ht'
    cases h

/-- At each original unary placement, the resolved fibre gives the
full signed fast test. All choices have degrees bounded by the fixed
top valence, so the test commutes with the finite fibre. -/
theorem secondPrinted_unary_placement_fiber_eq {s d : ℕ} (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) (q : Probe 2 (2 * (d + 1))) :
    let τ : ShellTree 0 := ⟨s, endpoints⟩
    (∑' A : {A : SecondCompleteRelativeIndex 0 d // secondCompletePrintedPlacement A =
        some ⟨⟨(.inl τ : ShellTree 1), rfl⟩, p⟩},
      torusPairing q (secondCompletePrintedSymbol a w z A.val q.color)) =
    torusPairing q ((secondTreeFastWords a ![(bareCoordinate a, 0), (w, z)] (.inl τ) 0 p).symbol d q.color) := by
  classical
  intro τ
  let child := inheritedDatum τ p
  let B := τ.valenceCap 0
  let E := unaryFiberEquiv d τ p
  let G (t : Σ m, UnaryFiberSources d m child) :=
    secondCompletePrintedSymbol a w z (unaryFiberIndex t.2) q.color
  let I := Σ m : Fin B, UnaryFiberSources d m.val child
  let EI : I ≃ (Σ m, UnaryFiberSources d m child) :=
    { toFun t := ⟨t.1.val, t.2⟩
      invFun t := ⟨⟨t.1, unaryFiber_degree_lt endpoints p t.2.2⟩, t.2⟩
      left_inv t := by cases t; rfl
      right_inv t := by cases t; rfl }
  rw [← E.tsum_eq]
  change (∑' t, torusPairing q (G t)) = _
  rw [← EI.tsum_eq (fun t => torusPairing q (G t))]
  letI V (m : Fin B) := secondPrintedChildSource_finite m.val child
  letI W (m : Fin B) : Fintype (SecondPrintedChildSource m.val child) := Fintype.ofFinite _
  have hcont (t : I) : Continuous (G (EI t)) := by
    simp only [G]
    exact continuous_const.mul (continuous_parentOrderedSymbol _ _ _ _)
  have hnorm (t : I) (k : Fin (2 * (d + 1)) → Momentum) :
      ‖G (EI t) k‖ ≤ ‖G (EI t) 0‖ := by
    simp only [G, unaryFiberSymbol_eq, norm_mul, norm_parentOrderedSymbol_point_eq_at_zero, le_refl]
  have h := torusPairing_hasSum_of_norm_bound q (fun t => G (EI t)) hcont
    ((hasSum_fintype (fun t => ‖G (EI t) 0‖)).summable) hnorm
  rw [h.tsum_eq]
  apply congrArg (torusPairing q)
  funext k
  rw [tsum_fintype, Fintype.sum_sigma]
  let P := ShellTree.words a 0 (fun _ => (w, 0)) τ 0 p
  have hP : ∀ M ∈ P, M.1 < B := fun M hM =>
    τ.words_mem_valence_le a 0 (fun _ => (w, 0)) 0 p M hM
  have hsym : (secondTreeFastWords a ![(bareCoordinate a, 0), (w, z)] (.inl τ) 0 p).symbol d q.color k =
      (contractFastChildren 1 z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol d q.color k := by
    rfl
  rw [hsym, secondUnaryFast_symbol_eq_unprojected z hz,
    weightedResponse_sum_degrees P B hP (rescaleEven z)
      (fun m v => secondUnaryFastResponse z m q.color k v)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  let R := secondUnaryFastResponse z m.val q.color k
  let L := secondChildPointTestLinear (fun u => R (fun i => planeFieldAt (u i)))
  change (∑ t : UnaryFiberSources d m.val child, G ⟨m.val, t⟩ k) =
    rescaleEven z m.val * P.response m.val R
  have hfin : (∑' t : UnaryFiberSources d m.val child, G ⟨m.val, t⟩ k) =
      ∑ t : UnaryFiberSources d m.val child, G ⟨m.val, t⟩ k := tsum_fintype _
  rw [← hfin]
  change (∑' t : UnaryFiberSources d m.val child,
      secondCompletePrintedSymbol a w z (unaryFiberIndex t) q.color k) = _
  rw [unaryFiberSymbols_sum_eq]
  change L (secondPrintedSourcePointCoefficients a w z m.val child) = _
  rw [← secondResolvedChildPointCoefficients_eq_source a w z m.val child]
  have hcoeff := secondPrintedUnaryChildPointCoefficients_fast_eq a w z hz
    (m := m.val) endpoints p q.color k
  change L (secondTreeWordsPointCoefficients m.val (P.flatMap (prepareWord z))) =
    L (secondResolvedChildPointCoefficients a w z m.val child.1 child.2) at hcoeff
  rw [← hcoeff, secondTreeWordsPointCoefficients_response _ _ _ R (fun _ => rfl),
    prepareWords_unaryFast_response z hz]

end TiltedIsing.Impl.Reference.GMT17Printed
