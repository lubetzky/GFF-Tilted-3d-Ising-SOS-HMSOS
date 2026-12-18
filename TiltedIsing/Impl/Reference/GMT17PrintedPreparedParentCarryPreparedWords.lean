-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryJets
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # Signed quartic replacements at the prepared child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The normalized coefficient of one resolved occurrence of a four-field
inherited word, before subtracting its local part. -/
noncomputable def preparedParentResolvedQuarticWeight (z : ℝ) (M : PlaneGroupedMonomial 1)
    (v : Fin 4 → Leg) : ℂ :=
  rescaleEven z 1 * M.weight * ∏ i, M.field i (v i)

/-- The fresh endpoint contributes one positive word with the prescribed
weight already in normalized native units. This is the `Sum.inl` child
in the positive-shell clause of `ShellTree.words`. -/
theorem preparedParentFreshQuartic_response (j : ℕ) (s : ShellHistory (j + 1))
    (x : Position) (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) :
    (localWord (s (Fin.last (j + 1))).1 x).response 1 R =
      ((s (Fin.last (j + 1))).1 : ℂ) * R (fun i => planeFieldAt (x, i)) := by
  simp [localWord, TreeWords.response]

/-- Resolve the actual inherited preparation, keeping its own collapsed
word and the normalization of its own coefficient. The response can
hold every other parent field and the dressed covariance fixed. -/
theorem preparedParentInheritedQuartic_response (z : ℝ) (M : PlaneGroupedMonomial 1)
    (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) :
    (prepareWord z ⟨1, M⟩).response 1 R =
      ∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
        preparedParentResolvedQuarticWeight z M v *
          (R (fun i => planeFieldAt (v i)) -
            R (fun i => planeFieldAt ((v 0).1, (v i).2))) := by
  classical
  rw [prepareWord_response_eq_resolved_points, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hv :
      (∑ j : Fin (secondRemainderTermCount 1), secondRemainderTermWeight 1 v j *
        R (fun b => planeFieldAt (secondRemainderTermWord 1 v j b))) =
      R (fun b => planeFieldAt (v b)) - R (fun b => planeFieldAt ((v 0).1, (v b).2)) := by
    change (∑ j : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    change 1 * R (fun b => planeFieldAt (v b)) +
      (-1) * R (fun b => planeFieldAt ((v 0).1, (v b).2)) = _
    ring
  rw [hv, preparedParentResolvedQuarticWeight]
  ring

/-- Replace the embedding of the inherited collapsed word at a selected
child. The same parent response acts on both embeddings, with the original
uncollapsed contribution present on both sides. -/
theorem preparedParentInheritedQuartic_mark {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : Fin (2 * (d + 1)) → Momentum) (i : Fin (s + 1)) (hi : degree i = 1)
    (F : PlaneSlot degree → PlaneField) (z : ℝ) (M : PlaneGroupedMonomial 1)
    (alt : (Fin 4 → Leg) → Fin 4 → PlaneField) :
    let R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ :=
      cast (congrArg (fun n : ℕ =>
        MultilinearMap ℂ (fun _ : Fin (2 * (n + 1)) => PlaneField) ℂ) hi)
        (secondParentChildResponse C c p i F)
    let E := Fintype.piFinset (fun b => (M.field b).support)
    (prepareWord z ⟨1, M⟩).response 1 R -
        (∑ v ∈ E, preparedParentResolvedQuarticWeight z M v *
          (R (fun b => planeFieldAt (v b)) - R (alt v))) =
      ∑ v ∈ E, -(preparedParentResolvedQuarticWeight z M v *
        (R (fun b => planeFieldAt ((v 0).1, (v b).2)) - R (alt v))) := by
  classical
  intro R E
  rw [preparedParentInheritedQuartic_response, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- An already-local four-leg word has zero inherited response after its
own collapse, even when the prescribed quartic at that shell is different. -/
theorem preparedParentPrepareOnsite_response_eq_zero (z : ℝ) (w : ℂ) (x : Position)
    (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) :
    (prepareWord z ⟨1, ⟨w, fun i => planeFieldAt (x, i)⟩⟩).response 1 R = 0 := by
  classical
  rw [preparedParentInheritedQuartic_response]
  have hs (i : Fin 4) : (planeFieldAt (x, i)).support = {(x, i)} :=
    Finsupp.support_single _ one_ne_zero
  simp only [hs, Fintype.piFinset_singleton, Finset.sum_singleton, sub_self, mul_zero]

/-- On the prescribed prefix `(0, u₁, 0)`, the actual middle singleton
has one fresh carry in per-cell units. That onsite word has zero inherited
response at the next normalization, and the next printed singleton
inserts zero. The middle ratio and the receiving ratio are independent. -/
theorem preparedParentPrescribedMiddleCarry (D : InfraredShellData) (V : JetKernel chartCellFermi)
    (u₁ z₁ z₂ : ℝ) (hu₁ : u₁ ≠ 0)
    (q : Probe 3 4) (p : Fin 4 → Momentum)
    (hp : ∑ i, chartSignedPhysicalMomentum p i = 0) :
    let s : ShellHistory 2 := ![(0, 0), (4 * u₁, z₁), (0, z₂)]
    let h : ℕ → JetFlowLocalVector × ℂ := fun k =>
      ((0, 0, if k = 1 then (2 * u₁ : ℂ) else 0),
        if k = 1 then (z₁ : ℂ) else if k = 2 then (z₂ : ℂ) else 0)
    let out := (chartTwoStartUnitCandidate D).rootOut V h 1
    (s 1).1 ≠ 0 ∧
      (∃ i : out.Ix,
        preparedParentPrintedCarryStart ((s 1).1 : ℂ) 0 p +
            preparedParentPrintedCarryStart ((s 1).1 : ℂ) e₁ p -
            (out.term i).symbol 3 id p =
          preparedParentCarryTransport ((s 1).1 : ℂ) (preparedParentCarryPhase p)) ∧
      (∀ (x : Position) (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ),
        TreeWords.response ((localWord (s 1).1 x).flatMap (prepareWord (s 2).2)) 1 R = 0) ∧
      Functional.treeValue 0 2 s 1 (GN.trivial 1) q = 0 := by
  intro s h out
  have hw : ((s 1).1 : ℂ) = 2 * (h 1).1.2.2 := by
    norm_num [s, h]
    ring
  refine ⟨by simpa [s] using hu₁, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_sub_eq D 0 V h
    exact ⟨i, by simpa only [hw, Nat.zero_add] using hi p hp⟩
  · intro x R
    simpa only [localWord, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      preparedParentPrepareOnsite_response_eq_zero (s 2).2 ((s 1).1 : ℂ) x R
  · change localQuartic 3 (s (Fin.last 2)).1 1 q = 0
    change localQuartic 3 0 1 q = 0
    simp [localQuartic, localQuarticSymbol, torusPairing]

end TiltedIsing.Impl.Reference.GMT17Printed
