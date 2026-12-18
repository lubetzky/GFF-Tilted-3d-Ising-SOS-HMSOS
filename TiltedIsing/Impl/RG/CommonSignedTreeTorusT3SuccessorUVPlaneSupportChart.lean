-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReleasedPlaneLabels
import Mathlib.Tactic

/-! # Ordered support coordinates for the UV plane window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The support lookup in the ordered raw plane kernel uses the negative of
the Kasteleyn position. Retain the geometric enumeration for the convolution,
and use its image under the signed coordinate map for the support lookup. -/
@[expose] def uvPlaneSupportSites (sites : ℕ ≃ HexCoord) : ℕ ≃ HexCoord :=
  sites.trans (torusFirstStepModeCoordinates.toEquiv.trans (Equiv.neg HexCoord))

/-- Both enumerations use the same finite label, with its original colour.
Only the coordinate stored in the ordered support changes. -/
theorem uvPlaneSupportSites_windowOutput {d : ℕ}
    (sites : ℕ ≃ HexCoord) (j : Fin (2 * d)) :
    firstTreeWindowOutput (uvPlaneSupportSites sites) d j =
      ((firstTreeWindowOutput sites d j).1,
        -torusFirstStepModeCoordinates (firstTreeWindowOutput sites d j).2) := by
  by_cases hj : j.val < d <;>
    simp only [firstTreeWindowOutput, uvPlaneSupportSites, hj, dite_true, dite_false,
      Equiv.trans_apply, Equiv.neg_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]

/-- On an ordered raw query, a label sequence has precisely the required
support and colours when its geometric sites have the queried mode coordinates. -/
theorem uvPlaneSupportSites_assignment_iff {t d : ℕ}
    (sites : ℕ ≃ HexCoord) (a : Fin t → Fin 4) (x : Fin t → Pt)
    (label : Fin t → Fin (2 * d)) :
    firstTreeWindowOutput (uvPlaneSupportSites sites) d ∘ label =
        initialEndpoint_originalTuple a (fun i => -x i) ↔
      ∀ i, (firstTreeWindowOutput sites d (label i)).1 = initialEndpoint_originalColor (a i) ∧
        torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (label i)).2 = x i := by
  constructor
  · intro h i
    have hi := congrFun h i
    rw [Function.comp_apply, uvPlaneSupportSites_windowOutput] at hi
    exact ⟨congrArg Prod.fst hi, neg_inj.mp (congrArg Prod.snd hi)⟩
  · intro h
    funext i
    rw [Function.comp_apply, uvPlaneSupportSites_windowOutput, initialEndpoint_originalTuple,
      (h i).1, (h i).2]

/-- At fixed ordered positions an assignment occurs once precisely when the
corresponding geometric sites belong to the original finite window. -/
theorem uvPlaneSupportSites_existsUnique_assignment_iff {t d : ℕ}
    (sites : ℕ ≃ HexCoord) (a : Fin t → Fin 4) (x : Fin t → Pt) :
    (∃! label : Fin t → Fin (2 * d),
      firstTreeWindowOutput (uvPlaneSupportSites sites) d ∘ label =
        initialEndpoint_originalTuple a (fun i => -x i)) ↔
      ∀ i, sites.symm (torusFirstStepModeCoordinates.symm (x i)) < d := by
  rw [physicalT3_planePatchLabels_existsUnique_iff]
  have h (i : Fin t) : (uvPlaneSupportSites sites).symm (-x i) =
      sites.symm (torusFirstStepModeCoordinates.symm (x i)) := by
    apply (uvPlaneSupportSites sites).injective
    rw [Equiv.apply_symm_apply]
    simp only [uvPlaneSupportSites, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.neg_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, AddEquiv.apply_symm_apply]
  simp only [h]

/-- A coefficient of the actual outgoing wave reads the same mode position
as the raw Fermi phase and the lower self pairing. Both colour units and
the zero in a mismatched colour are retained. -/
theorem uvUnaryPlaneWindowEmit_apply_of_supportChart {n d t : ℕ}
    (site : Fin n → Pt) (sites : ℕ ≃ HexCoord) (u : ℂ) (kernel : Pt → ℂ)
    (a : Fin t → Fin 4) (x : Fin t → Pt) (label : Fin t → Fin (2 * d))
    (h : firstTreeWindowOutput (uvPlaneSupportSites sites) d ∘ label =
      initialEndpoint_originalTuple a (fun i => -x i))
    (i : Fin n) (white : Bool) (j : Fin t) :
    (uvUnaryPlaneWindowEmit site sites u kernel
      (if white then whiteVector i else blackVector i)) (label j) =
      if (if white then (1 : Fin 4) else 0) = initialEndpoint_originalColor (a j) then
        if white then u⁻¹ * kernel (x j - site i) else u * kernel (site i - x j)
      else 0 := by
  obtain ⟨hc, hx⟩ := (uvPlaneSupportSites_assignment_iff sites a x label).mp h j
  rw [uvUnaryPlaneWindowEmit_apply, hx, ← hc]
  by_cases hj : (label j).val < d
  · have hle : ¬ d ≤ (label j).val := Nat.not_le.mpr hj
    cases white <;> simp [firstTreeWindowOutput, hj, hle]
  · have hle : d ≤ (label j).val := Nat.le_of_not_gt hj
    cases white <;> simp [firstTreeWindowOutput, hj, hle]

/-- The original finite prepared coefficient admits the charted support
enumeration with the unchanged geometric emission map. The same cutoff
therefore supplies child totals for the ordered receiving test. -/
theorem physicalT3_planeUVChartedWindow_preparedRows_total
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights)
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (site : Fin n → Pt) (sites : ℕ ≃ HexCoord) (u : ℂ) (kernel : Pt → ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    {p : Fin 2 → ℝ × ℝ} (J : JetKernel p) (gc : JetKernelOneStepPairingData p)
    (A : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (k : ℕ) (w : SourceWord) (t : ℕ) (a : Fin t → JetLeg) (x : Fin t → Pt) :
    let emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d := uvUnaryPlaneWindowEmit site sites u kernel
    let readSites := uvPlaneSupportSites sites
    let read := physicalT3PlaneOuterOrder D β ξ weights C loc emit inputs
    let rows := physicalT3PlaneOuterOrderRows D β ξ weights C loc emit inputs
    (physicalT3PlanePreparedRows A F H l gc
      (physicalT3PlaneOuterRawRows J readSites orders rows) k w t a x).total =
      physicalT3PlanePrepared A F H l gc
        (physicalT3PlaneOuterRaw J readSites orders read) k w t a x := by
  intro emit readSites read rows
  exact physicalT3PlanePreparedRows_total_of_outerTotals A F H l gc _ _
    (physicalT3PlaneOuterRawRows_total_of_orderTotals J readSites orders read rows
      (physicalT3PlaneOuterOrderRows_total D β ξ weights C loc emit inputs)) k w t a x

end TiltedIsing.Impl.RG.Packet3
