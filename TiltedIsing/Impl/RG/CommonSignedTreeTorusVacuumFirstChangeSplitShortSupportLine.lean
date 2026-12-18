-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
import Mathlib.Tactic

/-! # Quotient support lines for the short-lift comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- A directed short line uses the weighted mass on the entire
displacement fibre in the reflected Fourier coordinates. -/
@[expose] noncomputable def vacuumShortQuotientLine (T : RGTorusShape)
    (mass : HexCoord → ℝ) (x y : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ :=
  vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
    (torusFirstStepModeCoordinates x.out - torusFirstStepModeCoordinates y.out)

/-- A fibre majorant can be evaluated at the actual lifted positions
of a short row. -/
theorem vacuumShortQuotientLine_eq_of_positions (T : RGTorusShape) (mass : HexCoord → ℝ)
    (x y : HexCoord ⧸ rgPeriodLattice T.basis) (a b : HexCoord)
    (ha : (a : HexCoord ⧸ rgPeriodLattice T.basis) = x)
    (hb : (b : HexCoord ⧸ rgPeriodLattice T.basis) = y) :
    vacuumShortQuotientLine T mass x y =
      vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
        (torusFirstStepModeCoordinates a - torusFirstStepModeCoordinates b) := by
  let Γ := rgPeriodLattice T.basis
  have hda : a-x.out ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp (ha.trans (Quotient.out_eq _).symm)
  have hdb : b-y.out ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp (hb.trans (Quotient.out_eq _).symm)
  let γ : Γ := ⟨(a-x.out)-(b-y.out), sub_mem hda hdb⟩
  have hd : torusFirstStepModeCoordinates a - torusFirstStepModeCoordinates b =
      (torusFirstStepModeCoordinates x.out - torusFirstStepModeCoordinates y.out) +
        (torusFirstStep_periodModeEquiv T γ).val := by
    change _ = _ + torusFirstStepModeCoordinates γ.val
    rw [show γ.val = (a-x.out)-(b-y.out) from rfl, map_sub, map_sub, map_sub]
    abel
  rw [hd, vacuumShortLineMajorant_add_period]
  rfl

/-- The symmetric line on the original support, before the Wick
orientation factor and the deleted-slot price. -/
@[expose] noncomputable def vacuumShortSupportLine (T : RGTorusShape) (mass : HexCoord → ℝ)
    (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ENNReal.ofReal (vacuumShortQuotientLine T mass x.1 y.1 +
    vacuumShortQuotientLine T mass y.1 x.1)

/-- Summing the positive short-line mass over the quotient gives two
directions and two site colours, with no extra volume factor. -/
theorem vacuumShortSupportLine_row_le (T : RGTorusShape) (mass : HexCoord → ℝ)
    (hm₀ : ∀ d, 0 ≤ mass d) (hm : Summable mass)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' z, vacuumShortSupportLine T mass x z) ≤ ENNReal.ofReal (4 * ∑' d, mass d) := by
  classical
  let I := rgBerezinCoordinateIndex T
  let z (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : HexCoord := (I i).out
  let Γ := torusFirstStepModePeriodLattice T
  let q (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) := torusFirstStepModeCoordinates (z i)
  let p := torusFirstStepModeCoordinates x.1.out
  have hz : Function.Injective (fun i => (q i : HexCoord ⧸ Γ)) := by
    intro i k h
    apply I.injective
    change torusFirstStepModeQuotientEquiv T (z i : HexCoord ⧸ rgPeriodLattice T.basis) =
      torusFirstStepModeQuotientEquiv T (z k : HexCoord ⧸ rgPeriodLattice T.basis) at h
    exact (Quotient.out_eq (I i)).symm.trans
      (((torusFirstStepModeQuotientEquiv T).injective h).trans (Quotient.out_eq (I k)))
  have hl : (∑ r, vacuumShortQuotientLine T mass x.1 r) ≤ ∑' d, mass d := by
    rw [← I.sum_comp]
    apply vacuumShortLineMajorant_row_le Γ mass hm₀ hm (fun i => p - q i)
    intro i k h
    simp only [QuotientAddGroup.mk_sub] at h
    exact hz (sub_right_injective h)
  have hr : (∑ r, vacuumShortQuotientLine T mass r x.1) ≤ ∑' d, mass d := by
    rw [← I.sum_comp]
    apply vacuumShortLineMajorant_row_le Γ mass hm₀ hm (fun i => q i - p)
    intro i k h
    simp only [QuotientAddGroup.mk_sub] at h
    exact hz (sub_left_injective h)
  have h₀ (x y : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ vacuumShortQuotientLine T mass x y :=
    tsum_nonneg (fun d => hm₀ _)
  let f (y : HexCoord ⧸ rgPeriodLattice T.basis) :=
    vacuumShortQuotientLine T mass x.1 y + vacuumShortQuotientLine T mass y x.1
  have hf (y : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ f y := add_nonneg (h₀ _ _) (h₀ _ _)
  change (∑' y : (HexCoord ⧸ rgPeriodLattice T.basis) × Bool, ENNReal.ofReal (f y.1)) ≤ _
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (hf _) (hf _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => add_nonneg (hf y) (hf y)), ENNReal.ofReal_le_ofReal_iff]
  · simp only [f, Finset.sum_add_distrib]
    linarith
  · exact mul_nonneg (by norm_num) (tsum_nonneg hm₀)

end TiltedIsing.Impl.RG.Packet3

