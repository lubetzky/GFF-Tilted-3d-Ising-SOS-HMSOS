-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
import Mathlib.Tactic

/-! # Colour normalization of emitted plane words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- The actual plane coefficients and the native grid coefficients
are related by reciprocal colour factors. The outgoing volume and
both gauge signs occur in this equality. -/
theorem vacuumPlanarSpatial_originalFieldColourNormalization
    (T : RGTorusShape) (y : Fin 3 → ℂ) (scale : ℝ) (hs : 0 < scale) :
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let g := torusFirstStepModeGauge y
    let B := -(f⁻¹*g)
    let W := -(f*N⁻¹*g⁻¹)
    let a : ℂ := Real.sqrt scale
    let r := a*N⁻¹/B
    r ≠ 0 ∧ r*B = a*N⁻¹ ∧ r⁻¹*W = a⁻¹ := by
  intro N f g B W a r
  have hN : N ≠ 0 := by
    have h : 0 < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := Fintype.card_pos
    dsimp only [N]
    exact_mod_cast h.ne'
  have hf : f ≠ 0 := by
    unfold f lastModeFourierNormalization
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)).ne'
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hB : B ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hf) hg)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero ha (inv_ne_zero hN)) hB
  refine ⟨hr,div_mul_cancel₀ _ hB,?_⟩
  have hBW : B*W = N⁻¹ := physicalTorusOuterFourier_pair_normalization T y
  have he : r * a⁻¹ = W := by
    calc
      _ = N⁻¹/B := by dsimp only [r]; field_simp [ha,hB]
      _ = _ := (div_eq_iff hB).mpr (hBW.symm.trans (mul_comm B W))
  have h := congrArg (r⁻¹ * ·) he
  rw [← mul_assoc,inv_mul_cancel₀ hr,one_mul] at h
  exact h.symm

/-- Reciprocal colour rescaling preserves a balanced exterior word
at every projected coordinate. The equality retains the order and
the individual emitted wave of each slot. -/
theorem vacuumPlanarSpatial_balancedEmittedWord_rescale
    {n d : ℕ} (black : Fin n → Prop) [DecidablePred black]
    (h : (Finset.univ.filter black).card = (Finset.univ.filter (fun i => ¬ black i)).card)
    (r : ℂ) (hr : r ≠ 0) (wave : Fin n → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => (if black i then r else r⁻¹) • wave i) =
      ExteriorAlgebra.ιMulti ℂ n wave := by
  rw [show ExteriorAlgebra.ιMulti ℂ n (fun i => (if black i then r else r⁻¹) • wave i) =
      (∏ i : Fin n, if black i then r else r⁻¹) • ExteriorAlgebra.ιMulti ℂ n wave from
    (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap.map_smul_univ _ _]
  have hp : (∏ i : Fin n, if black i then r else r⁻¹) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h, ← mul_pow, mul_inv_cancel₀ hr, one_pow]
  rw [hp,one_smul]

/-- The direct quadratic and quartic checks in the two repeated-mark
channels use the same colour rescaling. No permutation of the
surviving fields is introduced by the change of units. -/
theorem vacuumPlanarSpatial_unaryQuadQuart_emittedCoordinates_rescale
    {d : ℕ} (r : ℂ) (hr : r ≠ 0) (I : Finset (Fin (2*d)))
    (wave₂ : Fin 2 → GeneratorSpace d) (wave₄ : Fin 4 → GeneratorSpace d) :
    (monomialBasis d).coord I
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => (if i.val % 2 = 0 then r else r⁻¹) • wave₂ i)) =
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 2 wave₂) ∧
    (monomialBasis d).coord I
      (ExteriorAlgebra.ιMulti ℂ 4 (fun i => (if i.val % 2 = 0 then r else r⁻¹) • wave₄ i)) =
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4 wave₄) := by
  constructor
  · exact congrArg ((monomialBasis d).coord I)
      (vacuumPlanarSpatial_balancedEmittedWord_rescale (fun i => i.val % 2 = 0) (by decide) r hr wave₂)
  · exact congrArg ((monomialBasis d).coord I)
      (vacuumPlanarSpatial_balancedEmittedWord_rescale (fun i => i.val % 2 = 0) (by decide) r hr wave₄)

end TiltedIsing.Impl.RG.Packet3

