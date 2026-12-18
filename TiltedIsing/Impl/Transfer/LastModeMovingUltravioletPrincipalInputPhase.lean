-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # Cancellation of principal-image gauges before changing output roots -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- For an arbitrary ordered physical output word of a balanced
canonical choice, the local gauge at its actual lifted positions
cancels the external image phases. The remaining fast and external
slot factors turn the actual torus prefactor into the planar
prefactor. The physical colour signs cancel the window output signs
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPrincipalInputPhase_eq_planar
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (Z : Fin (r + 1) → HexCoord)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let k := firstTreeRoleCount role .external
    ∀ (out : Fin k → HexCoord) (sites : ℕ ≃ HexCoord) {dW : ℕ}
      (labelW : Fin k → Fin (2 * dW)),
    (∀ j, firstTreeWindowOutput sites dW (labelW j) =
      torusFirstStepImageOutputOccurrence (out j, !(slot j).2)) →
    let γ j := torusFirstStepImageVertexPhase y (out j, !(slot j).2)
    let g j := torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1)
      (slot j).1.2 (slot j).2 (out j) * torusFirstTreesPlanarOutputSign (labelW j)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
          (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) w).det)
    ΦT * (∏ j, γ j) * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
      ΦP := by
  intro n Sc K label idx role rowIx colIx slot τ R gB gW k out sites dW labelW hW γ g ΦT ΦP
  let ext j := torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1)
    (slot j).1.2 (slot j).2
  have hleg (j : Fin k) : γ j * g j = ext j := by
    let G := torusFirstStepLocalGauge y (out j, !(slot j).2)
    let u := torusFirstStepImageColourSign (!(slot j).2)
    have hG : G ≠ 0 := norm_ne_zero_iff.mp (by
      rw [show ‖G‖ = 1 from torusFirstStepLocalGauge_norm y _]
      exact one_ne_zero)
    have hs : torusFirstTreesPlanarOutputSign (labelW j) = u := by
      have hj : firstTreeWindowOutput sites dW (labelW j) = firstTreePlanarOccurrence (out j, (slot j).2) := by
        simpa only [torusFirstStepImageOutputOccurrence, Bool.not_not] using hW j
      rw [torusFirstTreesPlanarOutputSign_of_windowOutput sites (labelW j) (out j, (slot j).2) hj]
      unfold u torusFirstStepImageColourSign
      cases (slot j).2 <;> rfl
    have hu : u * u = 1 := by
      unfold u torusFirstStepImageColourSign
      cases (slot j).2 <;> norm_num
    dsimp only [g]
    rw [torusFirstStep_externalZeroImagePhase_eq_slotPhase, hs]
    change (u * G) * (ext j * G⁻¹ * u) = _
    calc
      _ = (u * u) * (G * G⁻¹) * ext j := by ring
      _ = _ := by rw [hu, mul_inv_cancel₀ hG, one_mul, one_mul]
  have hprod : (∏ j, γ j) * ∏ j, g j = ∏ j, ext j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => hleg j)
  have hslot : ((∏ i, gB i) * ∏ j, gW j) * (∏ j, ext j) =
      ∏ v, ∏ i, torusFirstStepSlotPhase y (Sc v) 0 i true *
        torusFirstStepSlotPhase y (Sc v) 0 i false :=
    torusFirstStep_bbfSlotPhase_prod y n _ Sc Z P hbal
  calc
    _ = ΦT * (((∏ i, gB i) * ∏ j, gW j) * ((∏ j, γ j) * ∏ j, g j)) := by ring
    _ = ΦT * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, ext j) := by rw [hprod]
    _ = _ := by
      rw [hslot]
      exact torusFirstStep_canonicalTuple_prefactor F T hT Q L M p hi hsmall w y hy0 hy1 hy2

end TiltedIsing.Impl.Transfer
