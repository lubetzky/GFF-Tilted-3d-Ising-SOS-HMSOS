-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Phased translation of the printed inherited top child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The phased translation on finitely supported printed fields. -/
noncomputable def printedFieldTranslate (x : Position) : PlaneField →ₗ[ℂ] PlaneField :=
  Finsupp.linearCombination ℂ fun v : Leg => fermiPhase v.2 x • planeFieldAt (v.1 + x, v.2)

theorem printedFieldTranslate_at (x : Position) (v : Leg) :
    printedFieldTranslate x (planeFieldAt v) = fermiPhase v.2 x • planeFieldAt (v.1 + x, v.2) :=
  translateFieldWithPhase_at x v

private theorem printedFieldTranslate_bare (x y : Position) :
    printedFieldTranslate x (bareFieldAt y) = bareFieldAt (y + x) :=
  translateFieldWithPhase_bare x y

/-- Translate the retained fields of a printed word with their Fermi phases.
Its signed amplitude and ordered field slots are preserved. -/
noncomputable def translatePrintedWord (x : Position) (M : WeightedWord) : WeightedWord :=
  ⟨M.1, ⟨M.2.weight, fun i => printedFieldTranslate x (M.2.field i)⟩⟩

private theorem groupedPfaffian_bare_translate (x : Position) {s : ℕ}
    {degree : Fin (s + 1) → ℕ} (site : PlaneSlot degree → Position)
    (fast : List (PlaneSlot degree)) :
    planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (fun b => bareFieldAt (site b + x)) =
      planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (fun b => bareFieldAt (site b)) := by
  unfold planeGroupedConnectedPfaffian
  refine Finset.sum_congr rfl fun P _ => ?_
  apply congrArg ((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) * ·)
  apply congrArg (fun C => planePfaffian C fast.length fast)
  funext b c
  simp only [covariance_bareFieldAt, add_sub_add_right_eq_sub]

private theorem contractFastWords_bare_translate (x : Position) {s : ℕ}
    (degree : Fin (s + 1) → ℕ) (site : PlaneSlot degree → Position) (weight : Fin (s + 1) → ℂ) :
    let M (y : Position) (i : Fin (s + 1)) : WeightedWord :=
      ⟨degree i, ⟨weight i, fun j => bareFieldAt (site ⟨i, j⟩ + y)⟩⟩
    contractFastWords 0 0 (M x) = (contractFastWords 0 0 (M 0)).map (translatePrintedWord x) := by
  classical
  intro M
  simp only [contractFastWords, List.map_flatMap, List.map_filterMap]
  congr 1
  funext m
  congr 1
  funext e
  dsimp only [M, add_zero]
  split_ifs
  · rfl
  · simp only [Option.map_some, translatePrintedWord, groupedPfaffian_bare_translate,
      Function.comp_def, printedFieldTranslate_bare, add_zero]

private theorem topWords_eq_append_at (a w : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (x : Position)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let t := topPlacementEquiv endpoints p
    let M (i : Fin (s + 1)) : WeightedWord := ⟨(endpoints i).degree, ⟨(endpoints i).activity a,
      fun j => bareFieldAt ((Fin.cases 0 t i + (endpoints i).sites j) + x)⟩⟩
    ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p =
      (if s = 0 then (endpoints 0).words a x else []) ++ contractFastWords 0 0 M := by
  intro t M
  let children : Fin (s + 1) → TreeWords := Fin.cases ((endpoints 0).words a x)
    (fun i => (endpoints i.succ).words a (x + (p.2 i).1))
  have hc : children = fun i => [M i] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [children, Fin.cases_zero, BareEndpoint.words, M, zero_add, add_comm]
    · simp only [children, Fin.cases_succ, BareEndpoint.words, M, t, topPlacementEquiv]
      congr 3
      funext b
      apply congrArg bareFieldAt
      change (x + (p.2 j).1) + (endpoints j.succ).sites b =
        ((p.2 j).1 + (endpoints j.succ).sites b) + x
      abel
  have h0 : children 0 = (endpoints 0).words a x := rfl
  change contractChildren 0 0 children = _
  rw [contractChildren, h0]
  congr 1
  rw [hc, contractFastChildren_singletons]

/-- Moving the actual printed top child from its first endpoint at zero
to the parent's placement translates the retained fields with their
Fermi phases. The signed top-shell Pfaffian is unchanged. -/
theorem topChild_words_translate (a w : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (x : Position)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p =
      (ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p).map (translatePrintedWord x) := by
  let degree (i : Fin (s + 1)) := (endpoints i).degree
  let site (b : PlaneSlot degree) :=
    Fin.cases 0 (topPlacementEquiv endpoints p) b.1 + (endpoints b.1).sites b.2
  let weight (i : Fin (s + 1)) := (endpoints i).activity a
  let M (y : Position) (i : Fin (s + 1)) : WeightedWord :=
    ⟨degree i, ⟨weight i, fun j => bareFieldAt (site ⟨i, j⟩ + y)⟩⟩
  let C (y : Position) := if s = 0 then (endpoints 0).words a y else []
  have hTop (y : Position) : ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ y p =
      C y ++ contractFastWords 0 0 (M y) :=
    topWords_eq_append_at a w endpoints y p
  have hCarry : C x = (C 0).map (translatePrintedWord x) := by
    unfold C
    split_ifs
    · simp only [BareEndpoint.words, List.map_cons, List.map_nil, translatePrintedWord, zero_add,
        printedFieldTranslate_bare, add_comm]
    · rfl
  have hFast : contractFastWords 0 0 (M x) =
      (contractFastWords 0 0 (M 0)).map (translatePrintedWord x) :=
    contractFastWords_bare_translate x degree site weight
  rw [hTop x, hTop 0, List.map_append]
  exact congrArg₂ List.append hCarry hFast

end TiltedIsing.Impl.Reference.GMT17Printed
