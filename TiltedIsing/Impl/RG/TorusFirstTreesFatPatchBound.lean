-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPositiveNodeEnvelope
public import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
import Mathlib.Tactic

/-! # Fat torus occurrence estimate from a patch determinant

This adapter feeds the actual torus entropy-patch determinant into the proved positive
occurrence estimate. The exceptional occurrence count remains explicit: the patch API counts
`S.dual.Residual`, and an occurrence-index map is needed to turn that into a subset of `Fin q`
(Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

/-- Exceptional occurrence slots obtained by transporting the failure of white-interiority
through a chosen bijection from occurrence indices to selected-patch indices. -/
@[expose] noncomputable def torusFirstTreesPatchExceptionalSlots
    {n q t : ℕ} (S : SelectedPatchSupport n t) (e : Fin q ≃ Fin n) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i => ¬ S.IsWhiteInterior (e i)

/-- The exceptional occurrence count is exactly the dual residual count under a bijection of
occurrence and patch indices. This is the finite-set part of the patch-to-node carrier bridge. -/
theorem torusFirstTreesPatchExceptionalSlots_card
    {n q t : ℕ} (S : SelectedPatchSupport n t) (e : Fin q ≃ Fin n) :
    (torusFirstTreesPatchExceptionalSlots S e).card = Fintype.card S.dual.Residual := by
  classical
  let E := torusFirstTreesPatchExceptionalSlots S e
  let f : {i : Fin q // i ∈ torusFirstTreesPatchExceptionalSlots S e} ≃ S.dual.Residual :=
    { toFun := fun i => ⟨e i.1, by
        change ¬ S.IsWhiteInterior (e i.1)
        simpa [torusFirstTreesPatchExceptionalSlots] using i.2⟩
      invFun := fun j => ⟨e.symm j.1, by
        simp only [E, torusFirstTreesPatchExceptionalSlots, Finset.mem_filter,
          Finset.mem_univ, true_and]
        simpa [SelectedPatchSupport.IsWhiteInterior] using j.2⟩
      left_inv := by intro i; apply Subtype.ext; simp
      right_inv := by intro j; apply Subtype.ext; simp }
  have hcardE : E.card = Fintype.card {i : Fin q // i ∈ E} := by simp [E]
  calc
    E.card = Fintype.card {i : Fin q // i ∈ E} := hcardE
    _ = Fintype.card S.dual.Residual := Fintype.card_congr f

/-- The dual residual estimate `η q` gives the `2ηq` exceptional-slot budget required by the
positive fat occurrence envelope. -/
theorem torusFirstTreesPatchExceptionalSlots_card_le_two
    {n q t : ℕ} (S : SelectedPatchSupport n t) (e : Fin q ≃ Fin n)
    (η : ℝ) (hη : 0 ≤ η)
    (hdual : (Fintype.card S.dual.Residual : ℝ) ≤ η * q) :
    ((torusFirstTreesPatchExceptionalSlots S e).card : ℝ) ≤ η * (2 * q) := by
  rw [torusFirstTreesPatchExceptionalSlots_card]
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

/-- The fat positive occurrence bound with the determinant supplied by the actual torus patch
matrix. The determinant premise is the full-support conclusion of
`torusEntropyPatchesNode_of_paritySignInput`; `hExceptionalSlots` is the remaining conversion of
the patch's dual residual forms to exceptional black occurrences.

This is a conditional helper. It does not add either premise to the source-facing node theorem. -/
theorem torusFirstTrees_fatPositiveNodeEnvelope_le_of_torusPatchMatrix
    (D : FirstIntegrationCutoff)
    {T : RGTorusShape} (n t : ℕ) (ST : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    {q : ℕ} (black white : Fin q → ℤ × ℤ)
    (whiteExternal blackExternal : Fin q → ℝ)
    (hwhite : ∀ i, 0 ≤ whiteExternal i)
    (hblack : ∀ i, 0 ≤ blackExternal i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Finset (Fin q)) (P ηnode εnode u Cext d A : ℝ),
        0 ≤ Cext → 1 ≤ A →
        (∀ i, whiteExternal i + Real.sqrt C ≤
          Real.sqrt (1 + u ^ 2) + Cext * Real.sqrt d) →
        (∀ i, i ∉ E → blackExternal i + Real.sqrt C ≤ 1 + Cext * Real.sqrt d) →
        (∀ i, i ∈ E → blackExternal i + Real.sqrt C ≤ A) →
        (E.card : ℝ) ≤ ηnode * (2 * q) →
        ∀ coefficient : ℂ,
          ‖coefficient‖ ≤ Real.exp (εnode * (2 * q)) →
          Real.exp ((P - ηnode) * q) ≤
            ‖(rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ →
          ‖coefficient /
              (rgTorusPatchMatrix ST
                (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ *
            torusFirstStepPartialWickContractionSum D Γ τ black white
              whiteExternal blackExternal ≤
            Real.exp ((-(P - ηnode) / 2 + εnode +
              (u ^ 2 / 2 + Cext * Real.sqrt d) + ηnode * Real.log A) * (2 * q)) := by
  obtain ⟨C, hC, hbound⟩ := torusFirstTrees_fatPositiveNodeEnvelope_le D
  refine ⟨C, hC, ?_⟩
  intro E P ηnode εnode u Cext d A hCext hA hwhiteCost hblackOrdinary
    hblackExceptional hExceptionalSlots coefficient hcoefficient hpatchDeterminant
  let determinant := (rgTorusPatchMatrix ST
    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
  apply hbound Γ τ hτ black white whiteExternal blackExternal hwhite hblack
    E P ηnode εnode u Cext d A hCext hA hwhiteCost hblackOrdinary
    hblackExceptional hExceptionalSlots coefficient determinant hcoefficient
  simpa [determinant] using hpatchDeterminant

/-! ## Statement

Lean statement, verbatim: `torusFirstTrees_fatPositiveNodeEnvelope_le_of_torusPatchMatrix`.

- `D`, `Γ`, `τ`, and `hτ` specify the fast covariance in the positive partial-Wick estimate.
- `T`, `ST`, `w`, and `y` specify the actual torus patch matrix.
- `hpatchDeterminant` is the full-support determinant gain from the entropy-patch conclusion.
- `E` and its cardinality premise are the exceptional occurrence subset and bound required by
  the positive fat envelope. To obtain them from the patch theorem, the dual residual forms must
  be mapped to black occurrence slots.
- The remaining cost and coefficient premises are exactly those of
  `torusFirstTrees_fatPositiveNodeEnvelope_le`.
- The conclusion is the fat positive occurrence estimate after division by the actual patch
  determinant.
- Source: Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
