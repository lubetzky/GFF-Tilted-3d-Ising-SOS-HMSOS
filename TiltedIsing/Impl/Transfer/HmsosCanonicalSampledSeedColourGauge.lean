-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalTail
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Colour gauges of the signed projected ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

/-- The two exterior colour factors multiply only the corresponding output
coordinates. The internal Gaussian covariance is held fixed. -/
theorem hmsosSampledUVProjectedTorusTuple_eq_colourProduct
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * d))) :
    hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i =
      ((rB : ℂ) ^ (U.filter (fun j => (out j).2 = true)).card *
        (rW : ℂ) ^ (U.filter (fun j => (out j).2 = false)).card) *
      hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U 1 1 i := by
  let a (j : Fin (2 * d)) : ℂ := if (out j).2 then rB else rW
  let L := gaussianDiagonalScale a
  have hv p :
      (LinearMap.id.prodMap L) (torusFirstTreesPhysicalSiteVector T cut y 1 1 out p) =
        torusFirstTreesPhysicalSiteVector T cut y rB rW out p := by
    rcases p with ⟨k, col⟩
    by_cases hc : col = 0
    all_goals
      simp only [torusFirstTreesPhysicalSiteVector, hc, ite_true, ite_false,
        LinearMap.prodMap_apply, LinearMap.id_apply, Complex.ofReal_one]
      congr 1
      funext j
      by_cases hj : (out j).2 = true
      · simp [L, a, gaussianDiagonalScale, hj, mul_neg]
      · have hj' := Bool.eq_false_iff.mpr hj
        simp [L, a, gaussianDiagonalScale, hj']
  have hi (P : RGTorusPattern T) (s : ℂ) :
      torusFirstTreesPhysicalSiteInput cut y rB rW out P s =
        ExteriorAlgebra.map (LinearMap.id.prodMap L)
          (torusFirstTreesPhysicalSiteInput cut y 1 1 out P s) := by
    simp only [torusFirstTreesPhysicalSiteInput, map_smul, map_list_prod, List.map_map,
      Function.comp_def, ExteriorAlgebra.map_apply_ι, hv]
  have ha : (∏ j ∈ U, a j) =
      (rB : ℂ) ^ (U.filter (fun j => (out j).2 = true)).card *
      (rW : ℂ) ^ (U.filter (fun j => (out j).2 = false)).card := by
    simp [a, Finset.prod_ite]
  unfold hmsosSampledUVProjectedTorusTupleCoefficient
  simp_rw [hi]
  rw [torusFirstStep_fastCumulant_naturality_of_external, initialEndpoint_diagonal_coordinate, ha]
  ring

/-- Only the product of the two colour weights enters the signed tuple.
The equality includes the free-source inputs and the scalar coordinate. -/
theorem hmsosSampledUVProjectedTorusTuple_eq_of_colourProduct
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW sB sW : ℝ)
    (hprod : rB * rW = sB * sW)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * d))) :
    hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i =
      hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U sB sW i := by
  by_cases h : (U.filter (fun j => (out j).2 = true)).card =
      (U.filter (fun j => (out j).2 = false)).card
  · rw [hmsosSampledUVProjectedTorusTuple_eq_colourProduct F β ξ hT w cut fast z y out rB rW i,
      hmsosSampledUVProjectedTorusTuple_eq_colourProduct F β ξ hT w cut fast z y out sB sW i,
      h, ← mul_pow, ← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hprod]
  · have hz (a b : ℝ) :
        hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U a b i = 0 :=
      not_not.mp (fun hnz =>
        h (hmsosSampledUVProjectedTorusTuple_chargeBalanced F β ξ hT w cut fast z y out a b i U hnz))
    rw [hz, hz]

/-- The output degree weight can be absorbed into the product of the two
colour factors. A physical representative of scale `c` therefore
dominates whenever the weighted geometric mean is at most `c`. -/
theorem hmsosSampledUVProjectedTorusTuple_weightedNorm_le_of_colourProduct
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    {q rB rW c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hguard : q * Real.sqrt |rB * rW| ≤ c)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * d))) :
    q ^ U.card * ‖hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out
        U rB rW i‖ ≤
      ‖hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out
        U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖ := by
  by_cases hzero : hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i = 0
  · simp [hzero]
  have hcount := hmsosSampledUVProjectedTorusTuple_chargeBalanced F β ξ hT w cut fast z y out rB rW i U hzero
  let k := (U.filter (fun j => (out j).2 = false)).card
  have hcard : U.card = k + k := by
    have h := U.card_filter_add_card_filter_not (fun j => (out j).2 = true)
    simpa only [Bool.not_eq_true, hcount, k] using h.symm
  have hprod : (c / Real.sqrt cut.cutoff.d.val) * (c * Real.sqrt cut.cutoff.d.val) = c * c := by
    field_simp [(Real.sqrt_pos.mpr cut.cutoff.d.property).ne']
  have hsquare : q * q * |rB * rW| ≤ c * c := by
    calc
      _ = (q * Real.sqrt |rB * rW|) * (q * Real.sqrt |rB * rW|) := by
        rw [show (q * Real.sqrt |rB * rW|) * (q * Real.sqrt |rB * rW|) =
          (q * q) * (Real.sqrt |rB * rW| * Real.sqrt |rB * rW|) by ring,
          Real.mul_self_sqrt (abs_nonneg _)]
      _ ≤ _ := mul_le_mul hguard hguard (mul_nonneg hq (Real.sqrt_nonneg _)) hc
  rw [hmsosSampledUVProjectedTorusTuple_eq_of_colourProduct F β ξ hT w cut fast z y out _ _ c c hprod i,
    hmsosSampledUVProjectedTorusTuple_eq_colourProduct F β ξ hT w cut fast z y out rB rW i,
    hmsosSampledUVProjectedTorusTuple_eq_colourProduct F β ξ hT w cut fast z y out c c i,
    hcount, ← mul_pow, ← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hc hc), hcard, pow_add, ← mul_pow, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hq hq) (abs_nonneg _)) hsquare _) (norm_nonneg _)

end TiltedIsing.Impl.Transfer
