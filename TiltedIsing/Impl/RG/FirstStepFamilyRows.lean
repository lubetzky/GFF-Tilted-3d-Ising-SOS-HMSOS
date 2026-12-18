-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyEdges
public import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.FirstNodeFatness
public import TiltedIsing.Impl.RG.FirstStepFamilyPadded
public import TiltedIsing.Impl.RG.FirstStepFamilyParameters
public import TiltedIsing.Impl.RG.FirstTreesActualLabelledSeries
import Mathlib.Tactic

/-! # Class-controlled row bounds for common family edges

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Every weighted row is bounded by eight times the
class envelope mass, uniformly over all members and physical roots.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

private theorem weighted_hex_row_sum (g : (ℤ × ℤ) → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hs : Summable g) (x : HexVertex) :
    (∑' y : HexVertex, ENNReal.ofReal (g (y.1-x.1))) =
      ENNReal.ofReal (2*∑' z, g z) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_bool,nsmul_eq_mul, Nat.cast_ofNat]
  rw [ENNReal.tsum_mul_left]
  have he : (∑' z : ℤ × ℤ, ENNReal.ofReal (g (z-x.1))) =
      ∑' z, ENNReal.ofReal (g z) := by
    exact (Equiv.subRight x.1).tsum_eq (fun z => ENNReal.ofReal (g z))
  rw [he,← ENNReal.ofReal_tsum_of_nonneg hg hs,ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- A spatial reserve below the class exponent keeps its mass bound. -/
theorem firstStepFamilyEnvelope_weighted (D : FirstStepFamilyData ι C)
    (a : ℝ) (ha : a ≤ C.rowExponent) :
    Summable (fun z => firstIntegrationTreeSpatialWeight a z*D.envelope z) ∧
      (∑' z, firstIntegrationTreeSpatialWeight a z*D.envelope z) ≤ C.rowMass := by
  have hdom (z) : firstIntegrationTreeSpatialWeight a z*D.envelope z ≤
      firstIntegrationTreeSpatialWeight C.rowExponent z*D.envelope z := by
    apply mul_le_mul_of_nonneg_right _ (D.envelope_nonneg z)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))
  have hs := D.envelope_summable.of_nonneg_of_le
    (fun z => mul_nonneg (Real.exp_pos _).le (D.envelope_nonneg z)) hdom
  exact ⟨hs,(hs.tsum_le_tsum hdom D.envelope_summable).trans D.envelope_mass⟩

private theorem symmetric_row_sum (g : (ℤ × ℤ) → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hs : Summable g) (x : HexVertex) :
    (∑' y : HexVertex, 2*(ENNReal.ofReal (g (y.1-x.1))+ENNReal.ofReal (g (x.1-y.1)))) =
      ENNReal.ofReal (8*∑' z, g z) := by
  have hrow := weighted_hex_row_sum g hg hs x
  have hreverse : (∑' y : HexVertex, ENNReal.ofReal (g (x.1-y.1))) =
      ∑' y : HexVertex, ENNReal.ofReal (g (y.1-x.1)) := by
    let e : HexVertex ≃ HexVertex :=
      (Equiv.subLeft (x.1+x.1)).prodCongr (Equiv.refl Bool)
    have he (y : HexVertex) : (e y).1-x.1 = x.1-y.1 := by
      change (x.1+x.1-y.1)-x.1 = x.1-y.1
      abel
    simp_rw [← he]
    exact e.tsum_eq (fun y : HexVertex => ENNReal.ofReal (g (y.1-x.1)))
  change (∑' y : HexVertex, 2*(ENNReal.ofReal (g (y.1-x.1))+ENNReal.ofReal (g (x.1-y.1)))) = _
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,hreverse,hrow]
  calc
    _ = ENNReal.ofReal (8*∑' z, g z) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
      ring

/-- The common symmetric edge has an explicit class-only row bound. -/
theorem firstStepFamilyEndpointEdges_row_le (D : FirstStepFamilyData ι C)
    (a : ℝ) (ha : a ≤ C.rowExponent) (x : HexVertex) :
    (∑' y, firstStepFamilyEndpointEdges D a x y) ≤ ENNReal.ofReal (8*C.rowMass) := by
  obtain ⟨hs,hmass⟩ := firstStepFamilyEnvelope_weighted D a ha
  rw [show (∑' y, firstStepFamilyEndpointEdges D a x y) =
    ENNReal.ofReal (8*∑' z, firstIntegrationTreeSpatialWeight a z*D.envelope z) from
      symmetric_row_sum _ (fun z => mul_nonneg (Real.exp_pos _).le (D.envelope_nonneg z)) hs x]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmass (by norm_num))

end TiltedIsing.Impl.RG
