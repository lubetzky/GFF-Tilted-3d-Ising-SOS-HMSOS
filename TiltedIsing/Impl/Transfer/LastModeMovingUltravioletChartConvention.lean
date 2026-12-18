-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartReadout
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
import Mathlib.Tactic

/-! # Physical occurrence labels in the moving ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- An ordered word of the moving grid chart and an ordered word of the
physical bulk image use the same reflected positions. Reading the
physical bulk image requires reversing the Boolean colours of the
grid word before applying the two-colour occurrence map (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletChartOccurrence_eq_bulkImage_flip
    {k : ℕ} (x : Fin k → HexCoord) (b : Fin k → Bool) (w : Fin k → Fin 2) :
    initialEndpoint_originalTuple (fun j => (ultravioletWordLabels id b w j).1)
        (fun j => -torusFirstStepModeCoordinates (x j)) =
      fun j => torusFirstStepImageOutputOccurrence (x j, !b j) := by
  funext j
  apply Prod.ext
  · cases h : b j <;> apply Fin.ext <;>
      simp [initialEndpoint_originalTuple, initialEndpoint_originalColor,
        ultravioletWordLabels, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence,
        jetBlackLabel, jetWhiteLabel, h]
  · rfl

/-- At each slot the physical bulk image in the original Boolean colour
has the complementary lattice label. In particular the two conventions
cannot be identified by the position reflection alone. -/
theorem lastMode_ultravioletChartOccurrence_ne_bulkImage_sameColour
    {k : ℕ} (x : Fin k → HexCoord) (b : Fin k → Bool) (w : Fin k → Fin 2) (j : Fin k) :
    initialEndpoint_originalTuple (fun i => (ultravioletWordLabels id b w i).1)
      (fun i => -torusFirstStepModeCoordinates (x i)) j ≠
        torusFirstStepImageOutputOccurrence (x j, b j) := by
  rw [lastMode_ultravioletChartOccurrence_eq_bulkImage_flip x b w]
  intro h
  have hcolor := congrArg (fun v : FieldOccurrence => v.1.val) h
  cases hb : b j <;>
    simp [hb, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence] at hcolor

/-- The reflected shell period character, after restoring the Fermi
phase on a single leg, agrees with the physical bulk period character
at the original Boolean colour (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletPeriodPhase_eq_bulkImage
    (T : RGTorusShape) (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ)
    (w : Fin 2) (b : Bool) (γ : rgPeriodLattice T.basis) :
    let η := torusFirstStepOrientationCharacter y
    let x := torusFirstStepModeCoordinates γ.val
    let τ := finiteVolumeBBFFlavorTwist p η⁻¹ w
    let a := if b then jetBlackLabel w else jetWhiteLabel w
    (if b then (τ (-x))⁻¹ else τ (-x)) *
      finiteVolumeJetChargeCharacter a (p w) (-x) =
      torusFirstStepImageBoundaryCharacter T y b γ := by
  intro η x τ a
  let φ := finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w)
  have hwhite : finiteVolumeJetChargeCharacter (jetWhiteLabel w) (p w) (-x) =
      (φ (-x))⁻¹ := by
    change Complex.exp (Complex.I * ((jetLabelSign (jetWhiteLabel w) *
        momentumPairing (p w) (rgIntegerDisplacement (-x)) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
        momentumPairing (p w) (rgIntegerDisplacement (-x)) : ℝ) : ℂ)))⁻¹
    rw [← Complex.exp_neg]
    congr 1
    simp [jetLabelSign, jetBlackLabel, jetWhiteLabel]
  have hτ : τ (-x) = φ (-x) * η x := by
    change φ (-x) * η⁻¹ (-x) = _
    rw [AddChar.inv_apply, neg_neg]
  have hφ : φ (-x) ≠ 0 := (φ.val_isUnit _).ne_zero
  have hη : η x ≠ 0 := (η.val_isUnit _).ne_zero
  cases b with
  | false =>
    change τ (-x) * finiteVolumeJetChargeCharacter (jetWhiteLabel w) (p w) (-x) = η x
    rw [hτ, hwhite]
    field_simp
  | true =>
    change (τ (-x))⁻¹ * φ (-x) = η (-x)
    rw [hτ, AddChar.map_neg_eq_inv η]
    field_simp

end TiltedIsing.Impl.Transfer
