-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import TiltedIsing.Impl.RG.TorusFirstStepImageEntryMass
import Mathlib.Tactic

/-! # The bare-fast tuple mass on actual plane production rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- Erase the exterior assignment only. Every primitive, balanced choice,
selected tree and compatible contraction is inherited unchanged. -/
@[expose] def UVPlaneFastTupleHistory.ofProduction
    {r d : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (h : PhysicalFieldBarePlanarHistory P d) : UVPlaneFastTupleHistory P :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- On one actual production row with empty source word the upper
envelope is the original fast history mass times the original outgoing
entries. The exterior coefficient and the two signs have joint norm
at most one. The arity factorial is applied to the actual ordered tuple. -/
theorem physicalT3_uvPlaneTuple_productionMass_le_of_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d : ℕ} (fast : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : Fin (r+1) → ↥inputs) (h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc emit inputs r [] I
    let H := UVPlaneFastTupleHistory.ofProduction h
    let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
    ‖R.amplitude ⟨P, Fin.elim0, h⟩‖ₑ ≤
      ((ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖) *
        H.mass fast fast 1) *
        ∏ i : Fin H.degree, ‖wave (H.emitter i).2 (h.2.2.2 i)‖ₑ) /
        ((r+1).factorial : ℝ≥0∞) := by
  intro R H wave
  let tuple := Subtype.val ∘ P
  let words := vacuumBarePlanarWords tuple
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let S := h.2.1.val
  let hist := h.2.2.1.val
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    fast (torusFirstStepModeCoordinates (label (b i)).1 - torusFirstStepModeCoordinates (label (w j)).1)
  let E := fun i : Fin H.degree => wave (H.emitter i).2 (h.2.2.2 i)
  let V := (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ _
    (fun i => Pi.single (h.2.2.2 i) 1))
  let a i := vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []
  let sign := f.wickSign * (contractionHistorySign hist : ℂ)
  let B := outerResidualIntegral S f.blackVertex f.whiteVertex hist C
  have hlabel (i : Fin (Fintype.card (FirstTreeInputSlot words))) :
      site (loc (label i)) = torusFirstStepModeCoordinates (label i).1 := by
    let v := (firstTreeInputWordFamily words).owner i
    apply hsite (P v).val (P v).property
    exact (vacuumPlanar_bareWords_mem_iff_support tuple _ _).mp (List.get_mem _ _)
  let Csite : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i j =>
    fast (site (loc (label i)) - site (loc (label j)))
  have hC : Csite.submatrix b w = C := by
    ext i j
    change fast (site (loc (label (b i))) - site (loc (label (w j)))) = C i j
    rw [hlabel, hlabel]
  let u (i : Fin H.degree) := wave (H.emitter i).2
  have hentry : torusFirstStepBBFCoordinateEntry Csite
      (firstTreeInputWordFamily words) (fun l => !(label l).2) id id (wave ∘ label) I h =
        sign * contractionCovarianceProduct C hist * B * (∏ i, E i) * V :=
    calc
      _ = torusFirstStepBBFCoordinateSummand f (Csite.submatrix b w) u I S hist h.2.2.2 := rfl
      _ = torusFirstStepBBFCoordinateSummand f C u I S hist h.2.2.2 :=
        congrArg (fun M => torusFirstStepBBFCoordinateSummand f M u I S hist h.2.2.2) hC
      _ = _ := rfl
  let fac := ((r+1).factorial : ℂ)⁻¹
  have hread : R.amplitude ⟨P, Fin.elim0, h⟩ =
      fac * (∏ i, a i) *
        (sign * contractionCovarianceProduct C hist * B * (∏ i, E i) * V) := by
    change (Nat.factorial 0 : ℂ)⁻¹ * fac *
      (∏ i, vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val
        (sourceAllocatedDirections (Fin.elim0 : Fin 0 → Fin (r+1)) Fin.elim0 i)) *
      torusFirstStepBBFCoordinateEntry Csite
        (firstTreeInputWordFamily words) (fun l => !(label l).2) id id (wave ∘ label) I h = _
    have hdirs (i : Fin (r+1)) :
        sourceAllocatedDirections (Fin.elim0 : Fin 0 → Fin (r+1))
          (Fin.elim0 : Fin 0 → CoefficientRgEdge) i = [] := rfl
    simp only [hdirs, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hentry, a]
  have hunit : ‖f.wickSign‖ = 1 := by
    obtain ⟨v, hv⟩ := f.wickSign_is_unit_sign
    rw [hv]
    exact firstTree_unitSign_norm v
  have hsign : ‖sign * V‖ ≤ 1 :=
    torusFirstStep_signedOutputFactor_norm_le_one h.2.2.2 I f.wickSign hunit
      (contractionHistorySign hist)
  have hn : ‖R.amplitude ⟨P, Fin.elim0, h⟩‖ ≤
      ((r+1).factorial : ℝ)⁻¹ * (∏ i, ‖a i‖) *
        (‖contractionCovarianceProduct C hist‖ * ‖B‖) * ∏ i, ‖E i‖ := by
    let z := fac * (∏ i, a i) * (contractionCovarianceProduct C hist * B) * ∏ i, E i
    have hr : R.amplitude ⟨P, Fin.elim0, h⟩ = z * (sign * V) :=
      hread.trans (by dsimp only [z]; ac_rfl)
    rw [hr, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hsign).trans_eq (by
      simp only [z, fac, norm_mul, norm_inv, Complex.norm_natCast, norm_prod])
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
  change _ = ((ENNReal.ofReal (∏ i, ‖a i‖) *
    (ENNReal.ofReal (1 ^ H.degree) * ENNReal.ofReal (‖contractionCovarianceProduct C hist‖ * ‖B‖))) *
    ∏ i, ‖E i‖ₑ) / ((r+1).factorial : ℝ≥0∞)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (E i))]
  simp only [one_pow, ENNReal.ofReal_one, one_mul, ofReal_norm, div_eq_mul_inv]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
