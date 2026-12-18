-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
import Mathlib.Tactic

/-! # Complete printed placement fibres in signed forest coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The printed endpoint in the occurrence expansion. The standalone
quartic tree has the original native test, and each nontrivial tree uses
its actual signed forest and joint relative placements. -/
@[expose] noncomputable def preparedParentChargeForestFibre (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    GN (j + 1) d → ℂ
  | .inl hd => preparedParentChargeFibre a j s d q (.inl hd)
  | .inr τ => ∑ γ : Fin (2 * (d + 1)) → Fin 4,
    ∑' p : τ.Positions (j + 1),
      torusPairing (preparedParentChargeProbe q γ) (τ.signedForestSymbol a (j + 1) s p d γ)

/-- D4 identifies the signed forest placement fibre with the entire
printed placement fibre at the same tree. -/
theorem preparedParentChargeForestFibre_eq_of_guards (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1) (d : ℕ)
    (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d) :
    preparedParentChargeForestFibre a j s d q τ = preparedParentChargeFibre a j s d q τ := by
  cases τ with
  | inl hd => rfl
  | inr τ =>
    unfold preparedParentChargeForestFibre preparedParentChargeFibre
    apply Finset.sum_congr rfl
    intro γ _
    exact (τ.hasSum_signedForestSymbol a (j + 1) s hZ hD hz d
      (preparedParentChargeProbe q γ)).tsum_eq

/-- The complete signed printed placement sum over its original trees.
The outer convergence is the printed step, and the inner identification
uses D4 on every entire signed placement test. -/
theorem preparedParentChargeForestFibre_hasSum_of_step (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (U : Action (j + 2)) (hU : Functional.Step a (j + 1) s U)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (preparedParentChargeForestFibre a j s d q)
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, U d (preparedParentChargeProbe q γ)) := by
  refine (preparedParentChargeFibre_hasSum_of_step a j s hZ hz U hU d q).congr_fun ?_
  intro τ
  exact preparedParentChargeForestFibre_eq_of_guards a j s hZ hU.1 hz d q τ

/-- Replay the new forest placement fibre against the existing second-shell
series, with its original arbitrary prescribed quartic and ratio. -/
theorem preparedParentChargeForestFibre_second (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    preparedParentChargeForestFibre a 0 ![(bareCoordinate a, 0), (w, z)] d q (.inr τ) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p, secondFoldedTerm a w z d τ (preparedParentChargeProbe q γ) p := by
  exact (preparedParentChargeForestFibre_eq_of_guards a 0 ![(bareCoordinate a, 0), (w, z)]
    hZ hD hz d q (.inr τ)).trans (preparedParentChargeFibre_second a w z hz hZ hD d τ q)

end TiltedIsing.Impl.Reference.GMT17Printed
