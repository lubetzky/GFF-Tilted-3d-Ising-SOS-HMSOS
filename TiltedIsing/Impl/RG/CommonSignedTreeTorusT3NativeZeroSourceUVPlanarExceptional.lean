-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrdinary
import Mathlib.Tactic

/-! # The endpoint-size complement of the regular planar UV tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical ENNReal

/-- The independent planar histories with an endpoint above the regular
size cutoff pay an exponential rate from the original endpoint-size
reserve. The bound applies whether or not their full footprint embeds. -/
theorem physicalT3_nativeUVPlanarExceptionalMass_of_weightedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) (σ μ cutoff : ℝ)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (B : ℝ≥0∞) :
    let I := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory P
    let row (a : I) := physicalT3NativeUVPlanarRow D β ξ w f a.2.1 a.2.2
    let root (a : I) := 0 ∈ physicalT3NativeUVPlanarCells a.2.1
    let weighted (a : I) := ENNReal.ofReal
      (((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) * ‖row a‖)
    let large (a : I) := ∃ v, cutoff ≤ ((a.2.1 v).edges.card : ℝ)
    (∑' a : I, if root a then weighted a else 0) ≤ B →
    (∑' a : I, if large a then ENNReal.ofReal
      ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.2.1 a.2.2‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-σ * cutoff)) * B := by
  intro I row root weighted large hMass
  let rate := Real.exp (-σ * cutoff)
  refine (show _ ≤ ∑' a : I, if root a ∧ large a then ENNReal.ofReal ‖row a‖ else 0
    from ENNReal.tsum_le_tsum fun a => ?_).trans ?_
  · by_cases hl : large a
    · by_cases hr : root a
      · have hd : 1 ≤ ((physicalT3NativeUVPlanarCells a.2.1).card : ℝ) :=
          by exact_mod_cast Finset.card_pos.mpr ⟨0, hr⟩
        rw [ite_eq_left hl, ite_eq_left ⟨hr, hl⟩, physicalT3NativeUVPlanarRootedRow,
          ite_eq_left hr, norm_div, Complex.norm_natCast]
        exact ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _) hd)
      · have hn : 0 ∉ physicalT3NativeUVPlanarCells a.2.1 := hr
        simp only [ite_eq_left hl, physicalT3NativeUVPlanarRootedRow, ite_eq_right hn,
          ite_eq_right (not_and_of_not_left _ hr), norm_zero, ENNReal.ofReal_zero, le_rfl]
    · simp only [ite_eq_right hl, ite_eq_right (not_and_of_not_right _ hl), le_rfl]
  apply vacuumRooted_tail_mass_le_of_reserve row weighted root large rate hMass
  intro a _ ha
  let n v : ℝ := (a.2.1 v).edges.card
  let z := physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2
  have h := physicalT3_nativeUVExceptionalRow_le_of_sizeReserve n
    (fun v => Nat.cast_nonneg _) z hσ hμ ha (row a)
  have hSize : 0 ≤ ∏ v, Real.exp (σ * n v) :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hLine : 0 ≤ ∏ l, firstIntegrationSpatialWeight μ (z l) :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hSize hLine)] at h
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

end TiltedIsing.Impl.RG.Packet3
