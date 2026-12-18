-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLabelFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowPin
import Mathlib.Tactic

/-! # The signed regular chart coefficient in the bulk row coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Convert the signed regular chart coefficient to the moving bulk row
summand with all inputs recentered at the first external site. The
boundary character compensates for the change of exterior lifts, and
the coefficient still carries its exterior coordinate and the Taylor
factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingPlanarLabelCoefficient.mul_offset_eq_bulkRow
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (cert : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (a₁ : ι) (r : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (value : Finset (Fin (2 * d)) → ℂ)
    (h : LastModeMovingPlanarLabelCoefficient cert L M p cut y D a₁ r out sites value)
    (hout : Function.Injective out) (hw : D.weights = cut.cutoff.weights)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient cert D.weights (fun _ => 1) (p j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p j)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2 * d))) (n : ℕ) (hU : U.card = n + 2) :
    let Γ := rgPeriodLattice T.basis
    let pin : Fin U.card := ⟨0, by omega⟩
    let en : Fin U.card ≃ U :=
      (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin U.card) := (en j).val
    let colour (j : Fin U.card) := (out (gT j)).2
    let pos (j : Fin U.card) := (out (gT j)).1
    let root := pos pin
    let tail (j : Fin (n + 1)) := pos (finCongr hU.symm j.succ)
    let col := colour ∘ finCongr hU.symm
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let row : TorusFirstStepImageRow Γ n := (col, fun j => tail j - root)
    let offset := ∏ j, torusFirstStepImageTwist T y n col j (E ⟨0, rfl⟩ j)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (infraredTorusImageEquiv Γ (pos j, 0), colour j)
    let sign := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gT j) 1))
    let rootRep := infraredTorusImageEquiv Γ (root, 0)
    let centred (Z : Fin (m + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun j => (firstBulkTranslatePattern ((Z j).val + -rootRep) (p j).1, (p j).2)⟩
    offset * value U =
      (phase⁻¹ * sign * ((m + 1).factorial : ℂ)) *
        ∑' z : (Fin (m + 1) → Γ) × (Fin (n + 1) → Γ),
          lastMode_movingBulkRowTerm cert L M D a₁ r sites T y n row (z.2, centred z.1) := by
  intro Γ pin en gT colour pos root tail col E row offset phase sign rootRep centred
  have hp : 0 < U.card := by omega
  let J := {δ : Fin U.card → Γ // δ pin = 0}
  let idx := (Fin (m + 1) → Γ) × J
  let word (z : idx) j := torusFirstStepImageOutputOccurrence
    (infraredTorusImageEquiv Γ (pos j, 0) + (z.2.val j).val, colour j)
  let twist (z : idx) := ∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (z.2.val j)
  let lift (Z : Fin (m + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
    ⟨m, fun j => firstBulkInputTranslation (Z j).val (p j)⟩
  let bulk (z : idx) := twist z * (initialEndpoint_orderingSign (word z) *
    movingFirstStepSignedGlobalCoefficient cert L M D a₁ r sites (lift z.1)
      (Finset.univ.image (word z)))
  let f : ℂ := (m + 1).factorial
  let c := phase⁻¹ * sign * f
  have hs := LastModeMovingPlanarLabelCoefficient.hasSum_pinnedFibre cert L M p cut y D a₁ r
    out sites value h hout hw hdet U hp
  have hbulk : HasSum (fun z : idx => c * bulk z) (value U) := by
    refine hs.congr_fun fun z => ?_
    symm
    change (phase⁻¹ * sign) * (twist z * (f * (initialEndpoint_orderingSign (word z) *
      movingFirstStepSignedGlobalCoefficient cert L M D a₁ r sites (lift z.1)
        (Finset.univ.image (word z))))) = c * bulk z
    dsimp only [c, bulk]
    ac_rfl
  have hrow : offset * (∑' z, bulk z) =
      ∑' z : (Fin (m + 1) → Γ) × (Fin (n + 1) → Γ),
        lastMode_movingBulkRowTerm cert L M D a₁ r sites T y n row (z.2, centred z.1) :=
    lastMode_movingBulkRowFibre_eq_pinned_of_degree cert L M D a₁ r sites T y ⟨m, p⟩ n U.card hU
      colour pos
  change offset * value U = c * _
  rw [← hbulk.tsum_eq, tsum_mul_left, ← hrow, mul_left_comm]

end TiltedIsing.Impl.Transfer
