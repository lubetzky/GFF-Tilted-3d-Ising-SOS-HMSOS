-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
public import TiltedIsing.Impl.RG.TorusFirstStepExternalFourierInversion
import Mathlib.Tactic

/-! # Recover the exact retained slow Fourier waves from spatial fields -/

public section
open Classical
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Dimers

private theorem sum_physicalColour {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (b : Bool) (f : (HexCoord ⧸ rgPeriodLattice T.basis) → ℂ) :
    (∑ j, if (out j).2 = b then f (out j).1 else 0) = ∑ q, f q := by
  calc
    _ = ∑ p : QuotientHexVertex (rgPeriodLattice T.basis),
        if p.2 = b then f p.1 else 0 :=
      Fintype.sum_equiv out _ _ (fun _ => rfl)
    _ = _ := by
      change (∑ p : ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool),
        if p.2 = b then f p.1 else 0) = _
      calc
        _ = ∑ q : HexCoord ⧸ rgPeriodLattice T.basis,
            ∑ a : Bool, if a = b then f q else 0 := by
          let g (q : (HexCoord ⧸ rgPeriodLattice T.basis) × Bool) :=
            if q.2 = b then f q.1 else 0
          convert Fintype.sum_prod_type g using 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext q
          simp
        _ = _ := by cases b <;> simp [Fintype.sum_bool]

/-- The actual balanced black spatial field transforms to the retained
black wave with the spatial colour sign and the balance factor.
All retained modes are included, even where the slow symbol is zero. -/
theorem torusFirstStep_physicalBlackField_sum_wave {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hη : 0 < torusFirstStepActualModeCutoff D.cutoff y η) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ j, (torusFirstTreesPhysicalSiteVector T D y rB rW out (b,0)).2 j * η (m (out j).1)) =
      -(rB : ℂ) * η (m (rgBerezinCoordinateIndex T b)) := by
  intro m
  let p := m (rgBerezinCoordinateIndex T b)
  let E := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  change (∑ j, (if (out j).2 = true then -(rB : ℂ) * E (m (out j).1 - p) else 0) *
    η (m (out j).1)) = _
  let f (q : HexCoord ⧸ rgPeriodLattice T.basis) := -(rB : ℂ) * E (m q - p) * η (m q)
  simp only [ite_mul, zero_mul]
  change (∑ j, if (out j).2 = true then f (out j).1 else 0) = _
  rw [sum_physicalColour out true f]
  calc
    _ = ∑ q, -(rB : ℂ) * E (q-p) * η q := Fintype.sum_equiv m.toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [torusFirstStep_actualExternal_blackWave_eq (T := T) D y hsep η hη p]

/-- The actual balanced white spatial field transforms to the retained
dual Fourier wave. The usual white gauge is restored by the original slow
Fourier change of coordinates, outside this identity. -/
theorem torusFirstStep_physicalWhiteField_sum_wave {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hη : 0 < torusFirstStepActualModeCutoff D.cutoff y η) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ j, (torusFirstTreesPhysicalSiteVector T D y rB rW out (w,1)).2 j * η (-m (out j).1)) =
      (rW : ℂ) * η (-m (rgBerezinCoordinateIndex T w)) := by
  intro m
  let p := m (rgBerezinCoordinateIndex T w)
  let E := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  change (∑ j, (if (out j).2 = false then (rW : ℂ) * E (p - m (out j).1) else 0) *
    η (-m (out j).1)) = _
  let f (q : HexCoord ⧸ rgPeriodLattice T.basis) := (rW : ℂ) * E (p - m q) * η (-m q)
  simp only [ite_mul, zero_mul]
  change (∑ j, if (out j).2 = false then f (out j).1 else 0) = _
  rw [sum_physicalColour out false f]
  calc
    _ = ∑ q, (rW : ℂ) * E (p-q) * η (-q) := Fintype.sum_equiv m.toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [torusFirstStep_actualExternal_whiteWave_eq (T := T) D y hsep η hη p]

end TiltedIsing.Impl.RG
