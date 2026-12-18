-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine

/-! # Pay the emitter diameter on the same short image fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- Weighting a short quotient line by its shortest displacement is
bounded by weighting every image in that line. The estimate uses one
directed image sum and passes to the symmetric support majorant. -/
theorem vacuumTorusSelectedSupportLine_short_le_weighted
    (T : RGTorusShape) (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    {α : ℝ} (hα : 0 ≤ α)
    (hSummable : Summable (fun x => firstIntegrationSpatialWeight α x * f x)) :
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    ∀ x y, vacuumTorusSelectedSupportLine T α C x y ≤
      vacuumShortSupportLine T (fun x => firstIntegrationSpatialWeight α x * f x) x y := by
  intro C x y
  let Γ := torusFirstStepModePeriodLattice T
  have hOne (x y : HexCoord ⧸ rgPeriodLattice T.basis) :
      vacuumTorusSelectedLineMass T α C x y ≤
        vacuumShortQuotientLine T (fun z => firstIntegrationSpatialWeight α z * f z) x y := by
    let d := torusFirstStepModeCoordinates x.out - torusFirstStepModeCoordinates y.out
    let a := firstIntegrationSpatialWeight α (d + (vacuumTreeShortestShift Γ d).val)
    have hx : 0 ≤ vacuumShortQuotientLine T f x y := tsum_nonneg fun _ => hf _
    have hNorm : ‖C ((rgBerezinCoordinateIndex T).symm x) ((rgBerezinCoordinateIndex T).symm y)‖ =
        vacuumShortQuotientLine T f x y := by
      simp only [C, Equiv.apply_symm_apply, Complex.norm_real, Real.norm_of_nonneg hx]
    change a * ‖C ((rgBerezinCoordinateIndex T).symm x) ((rgBerezinCoordinateIndex T).symm y)‖ ≤ _
    rw [hNorm]
    change a * (∑' γ : Γ, f (d + γ.val)) ≤
      ∑' γ : Γ, firstIntegrationSpatialWeight α (d + γ.val) * f (d + γ.val)
    have hinj : Function.Injective (fun γ : Γ => d + γ.val) :=
      fun _ _ eq => Subtype.ext (add_left_cancel eq)
    have hs : Summable (fun γ : Γ =>
        firstIntegrationSpatialWeight α (d + γ.val) * f (d + γ.val)) :=
      hSummable.comp_injective hinj
    have hle (γ : Γ) :
        a * f (d + γ.val) ≤ firstIntegrationSpatialWeight α (d + γ.val) * f (d + γ.val) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (vacuumTreeShortestShift_length_le Γ d γ)) hα)) (hf _)
    rw [← tsum_mul_left]
    have ha := hs.of_nonneg_of_le (fun γ => mul_nonneg (Real.exp_nonneg _) (hf (d + γ.val))) hle
    exact ha.tsum_le_tsum hle hs
  exact ENNReal.ofReal_le_ofReal (add_le_add (hOne x.1 y.1) (hOne y.1 x.1))

/-- Sum short marks after attaching the emitter weight to the selected
lines. The raised spatial rate enters the rooted support budget as
a weighted image sum, with the same degree price in each slot. -/
theorem UVNativeTupleHistory.shortWeightedMass_sum_le_of_historyBounds
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J}
    (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    {α : ℝ} (hα : 0 ≤ α)
    (hSummable : Summable (fun x => firstIntegrationSpatialWeight α x * f x))
    (mass : UVNativeTupleHistory P → ℝ≥0∞)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K) :
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    (∀ h, mass h ≤ h.selectedMass α C *
      (ENNReal.ofReal (K^(h.degree/2 + k)) * ∏ i, activity (P i))) →
    (∑ h : UVNativeTupleHistory P, ENNReal.ofReal (t^h.degree) * mass h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport
        (fun p => ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
          (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p)
        (fun x y => ENNReal.ofReal K *
          (2 * vacuumShortSupportLine T (fun x => firstIntegrationSpatialWeight α x * f x) x y)) P := by
  intro C hMass
  have hLines := vacuumTorusSelectedSupportLine_short_le_weighted T f hf hα hSummable
  refine (mass_sum_le_of_historyBounds α C mass activity ht hK hMass).trans ?_
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  apply Finset.sum_le_sum
  intro tree _
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply Finset.prod_le_prod'
  intro edge _
  unfold firstTreeSupportEdge
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hLines x y))

end TiltedIsing.Impl.RG.Packet3
