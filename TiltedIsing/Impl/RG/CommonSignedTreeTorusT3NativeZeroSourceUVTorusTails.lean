-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleTreeLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTailReserve
import Mathlib.Tactic

/-! # The original torus tails in the unmarked UV comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical ENNReal

noncomputable section

/-- The shortest selected-line displacement in the native mode coordinates,
formed from the original quotient occurrence labels. -/
@[expose] def physicalT3NativeUVTorusDisplacement {T : RGTorusShape} {k : ℕ}
    {p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))}
    (h : VacuumTorusTupleHistory p) (l : Fin h.2.1.val.toList.length) : HexCoord :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let i := h.2.2.1.val
  let x j := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label j).1).out
  let d := x (b (jetKernelOneStepHistoryBlackEmbedding i l)) -
    x (w (jetKernelOneStepHistoryWhiteEmbedding i l))
  d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val

/-- On the original rooted torus vacuum carrier, a long tree spends the
internal and selected-line length reserves of that history. A tuple
outside the regular chart range spends its own endpoint-size reserve.
The original signed contraction is used in the two bounds. -/
theorem physicalT3_nativeUVTorusTailMass_of_weightedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (root : HexCoord ⧸ rgPeriodLattice T.basis)
    (σ μ c cutoff sizeCut : ℝ) (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hcμ : c ≤ μ) (B : ℝ≥0∞) :
    let input {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) :
      Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := fun v => .inl (u v)
    let I := Σ k : ℕ, Σ u : Fin (k+1) → RGTorusPattern T, VacuumTorusTupleHistory (input u)
    ∀ ref : (a : I) → Fin (a.1+1) → TorusFirstTreesPlanarInput,
      (∀ a, (∀ v, vacuumTorusInputSize (input a.2.1 v) < sizeCut) →
        ∀ v, ((ref a v).edges.card : ℝ) = vacuumTorusInputSize (input a.2.1 v)) →
    let row (a : I) := physicalTorusOuterHistoryRow D β ξ hT cut y 0 C 0 ∅ ⟨input a.2.1, a.2.2⟩
    let rooted (a : I) := root ∈ witnessFirstStepVacuumCells ⟨a.1,input a.2.1⟩
    let size (a : I) v := vacuumTorusInputSize (input a.2.1 v)
    let mass (a : I) :=
      ENNReal.ofReal ‖(↑((∏ v, Real.exp (σ * size a v)) *
        ∏ l, firstIntegrationSpatialWeight μ (physicalT3NativeUVTorusDisplacement a.2.2 l)) : ℂ) * row a‖
    let long (a : I) := (∀ v, size a v < sizeCut) ∧
      cutoff ≤ (∑ v, vacuumInputConnectingLength (ref a v)) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVTorusDisplacement a.2.2 l))
    let large (a : I) := ∃ v, sizeCut ≤ size a v
    (∑' a : I, if rooted a then mass a else 0) ≤ B →
    (∑' a : I, if rooted a ∧ long a then ENNReal.ofReal ‖row a‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt cutoff)) * B ∧
    (∑' a : I, if rooted a ∧ large a then ENNReal.ofReal ‖row a‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-σ * sizeCut)) * B := by
  intro input I ref hsize row rooted size mass long large hMass
  constructor
  · apply vacuumRooted_tail_mass_le_of_reserve row mass rooted long _ hMass
    intro a _ ha
    have h := physicalT3_nativeUVLongRow_le_of_sizeAndLineReserves (ref a)
      (physicalT3NativeUVTorusDisplacement a.2.2) σ μ c cutoff hc hcσ hcμ (row a) ha.2
    simp_rw [hsize a ha.1] at h
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  · apply vacuumRooted_tail_mass_le_of_reserve row mass rooted large _ hMass
    intro a _ ha
    have hs : 0 ≤ σ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc).trans hcσ
    have h := physicalT3_nativeUVExceptionalRow_le_of_sizeReserve (size a)
      (fun v => by change 0 ≤ ((a.2.1 v).val.card : ℝ); positivity) (physicalT3NativeUVTorusDisplacement a.2.2)
      hs (hc.trans hcμ) ha (row a)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h

end

end TiltedIsing.Impl.RG.Packet3
