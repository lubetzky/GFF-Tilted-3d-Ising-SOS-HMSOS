-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedOuterExplicitRate

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal

/-- The absolute outer budgets with the spatial cap expressed in member exponents. -/
theorem vacuumPlanar_memberOuterBudgets_at_explicitRate
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (K : ∀ i : ι, FirstStepFamilyData (α i) C) (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val) (p : ℝ) (hp : 0 < p)
    (hpressure : ∀ i, p ≤ freeDimerPressure (K i).weights)
    (hmargin : VacuumPlanarMemberOuterCap C c.val p) :
    ∃ (aCap : {x : ℝ // 0 < x}) (ρm : NNReal) (B : ℝ≥0∞) (Rsrc : ℝ),
      aCap.val = min (min (min C.externalExponent C.rowExponent) 1 / 2) (p / 48) / 2 ∧
      0 < ρm ∧ B < ⊤ ∧ 0 < Rsrc ∧
      ∀ dOrd > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
          (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (i : ι) (z : α i) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
          (a : {x : ℝ // 0 < x}), a.val ≤ aCap.val →
          (∀ n (root : Fin (2*n)),
            (∑' j : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
              firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K i) z
                1 c.val (firstTreeWindowSite sites n) j) (firstTreeWindowOutput sites n)
                a.val root) ≤ ENNReal.ofReal dOrd) ∧
          firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q (K i) L T sites z)
            a c ρm ≤ B ∧
          (∀ J, MovingFirstStepSourceDoubleSummable Q (K i) L T sites z Rsrc J) := by
  let E := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val)
  let a₀ := min C.externalExponent C.rowExponent
  have hsp : CoefficientRgFirstStepSpatialUniformInputs (fun _ : ι => C)
      (fun i => freeDimerPressure (K i).weights) c.val p C.scale C.ordinaryMass E
        a₀ C.externalMass C.rowMass :=
    ⟨⟨by positivity, hp, C.scale_pos, hmargin, hpressure,
      fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      c.property.le, lt_min C.externalExponent_pos C.rowExponent_pos,
      fun _ => min_le_right _ _, fun _ => min_le_left _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨aCap, ρm, B, Rsrc, haCap, hρm, hB, hRsrc, houter⟩ :=
    vacuumPlanar_outerAbsoluteBudgets_at_explicitRate hexistence hparity K F c hc hsp
  refine ⟨aCap, ρm, B, Rsrc, haCap, hρm, hB, hRsrc, fun dOrd hdOrd => ?_⟩
  filter_upwards [houter dOrd hdOrd] with β hβ
  intro hβ' ξ hξ Q i z L T sites a ha
  obtain ⟨ho, hm, hs⟩ := hβ hβ' ξ hξ Q i z L T sites
  refine ⟨fun n root => ?_, (memberMarkedAbsoluteSeries_mono _ a aCap c ρm ha).trans hm, hs⟩
  exact (ENNReal.tsum_le_tsum fun j => memberMarkedPolynomialNorm_mono _ _ ha root).trans
    (ho n root)

end TiltedIsing.Impl.RG.Packet3
