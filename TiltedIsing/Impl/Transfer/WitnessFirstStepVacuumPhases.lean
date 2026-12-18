-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotProduct
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
import Mathlib.Tactic

/-! # Cancellation of slot phases for a fully contracted first-step tuple -/

public section

open scoped Classical

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- On a closing lift, the row and column slot phases cancel the difference
between the canonical torus and planar input prefactors at vacuum degree.
The balance premise ensures that the rows and columns have equal length,
and the vacuum premise says that they exhaust all slots. No exterior
ordering sign occurs (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepVacuum_slotPhase_prefactor
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (Z : Fin (r + 1) → HexCoord) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let t v := (firstTreeCanonicalInputData L M (p v)).2.1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ (hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
    firstTreeRoleCount role .external = 0 →
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
          (K v).det)) *
      ((∏ i, gB i) * ∏ j, gW j) =
      ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) w).det) := by
  intro n t Sc label idx P role hbal hvac rowIx colIx τ R gB gW K
  have hslot := torusFirstStep_bbfSlotPhase_prod y n t Sc Z P hbal
  haveI : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
    ⟨fun i => (Fin.cast hvac i).elim0⟩
  have hslots : (∏ i, gB i) * (∏ j, gW j) =
      ∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
        torusFirstStepSlotPhase y (Sc v) 0 k false := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hslot
  rw [hslots]
  exact torusFirstStep_canonicalTuple_prefactor F T hT Q L M p hi hsmall w y hy₀ hy₁ hy₂

end TiltedIsing.Impl.Transfer
