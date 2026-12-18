-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedOuter
public import TiltedIsing.Impl.RG.FirstStepFamilyScale
import Mathlib.Tactic

/-! # Absolute outer budgets on supplied kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge
open scoped ENNReal

private theorem memberTreeLength_nonneg {S : Finset FieldOccurrence} {x : FieldOccurrence}
    (hx : x ∈ S) : 0 ≤ anchoredTreeLength S := by
  classical
  obtain ⟨T, _, hT, _⟩ := anchoredTreeLength_attains_minimum S ⟨x, hx⟩
  rw [hT, supportTreeCost]
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf x y => exact Real.sqrt_nonneg _

private theorem memberMarkedPolynomialNorm_mono {n : ℕ} (X : Grassmann.Algebra n)
    (output : Fin (2*n) → FieldOccurrence) {a a' : ℝ} (ha : a ≤ a') (root : Fin (2*n)) :
    firstTreeMarkedPolynomialNorm X output a root ≤
      firstTreeMarkedPolynomialNorm X output a' root := by
  classical
  unfold firstTreeMarkedPolynomialNorm
  apply Finset.sum_le_sum
  intro U _
  split_ifs with hroot
  · have hlen := memberTreeLength_nonneg (Finset.mem_image_of_mem output hroot)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hlen)) (norm_nonneg _))
  · exact le_rfl

private theorem memberMarkedWeight_mono
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) (x : FieldOccurrence)
    (z : ℂ) (a a' c : {x : ℝ // 0 < x}) (ρ : NNReal) (ha : a.val ≤ a'.val) :
    (if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖z‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree m *
        Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ≤
    (if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖z‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree m *
        Real.exp (a'.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) := by
  classical
  split_ifs with hx
  · have hlen := memberTreeLength_nonneg hx
    have hc : 0 ≤ c.val := c.property.le
    have hρ : 0 ≤ (ρ : ℝ) := ρ.property
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hlen)) (by positivity))
  · exact le_rfl

private theorem memberMarkedAbsoluteSeries_mono {I : Type*}
    (X : I → Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a a' c : {x : ℝ // 0 < x}) (ρ : NNReal) (ha : a.val ≤ a'.val) :
    firstBulkSourceMarkedAbsoluteSeries X a c ρ ≤ firstBulkSourceMarkedAbsoluteSeries X a' c ρ := by
  unfold firstBulkSourceMarkedAbsoluteSeries
  exact iSup_mono fun x => ENNReal.tsum_le_tsum fun i =>
    ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun m =>
      memberMarkedWeight_mono S m x (X i S m) a a' c ρ ha

/-- A joint choice can reduce the spatial exponent in the existing signed
marked bound to meet the absolute outer exponent cap on the same member. -/
theorem vacuumPlanar_memberMarkedNorm_mono
    (X : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a a' c : {x : ℝ // 0 < x}) (ρ : NNReal) (ha : a.val ≤ a'.val) :
    firstBulkSourceMarkedNorm X a c ρ ≤ firstBulkSourceMarkedNorm X a' c ρ := by
  unfold firstBulkSourceMarkedNorm
  exact iSup_mono fun x => ENNReal.tsum_le_tsum fun S =>
    ENNReal.tsum_le_tsum fun m => memberMarkedWeight_mono S m x (X S m) a a' c ρ ha

/-- The fat-node margin at the full outer degree weight, measured on the
supplied class constants. The common lower pressure is chosen before the chart. -/
@[expose] def VacuumPlanarMemberOuterCap
    (C : FirstStepFamilyConstants) (c p : ℝ) : Prop :=
  firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤ p / 32

/-- An exterior cost bound fixed before the chart gives a positive scalar
cap that can be intersected with the selector's other scale caps. -/
theorem vacuumPlanar_memberOuterCap_of_costBound
    (C : FirstStepFamilyConstants) {c p A : ℝ} (hp : 0 < p)
    (hA : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) ≤ A)
    (hs : C.scale ≤ firstStepFamilyMarginScale p A) :
    VacuumPlanarMemberOuterCap C c p :=
  (firstStepFamilyMarginScale_spec hp C.scale_pos.le hs hA).2

/-- At every smaller positive spatial exponent the absolute outer bounds
hold with the supplied covariance, packing and site enumeration. The
exponent cap and the source and tuple bounds precede temperature. -/
theorem vacuumPlanar_memberOuterBudgets_of_outerCap
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (K : ∀ i : ι, FirstStepFamilyData (α i) C) (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val) (p : ℝ) (hp : 0 < p)
    (hpressure : ∀ i, p ≤ freeDimerPressure (K i).weights)
    (hmargin : VacuumPlanarMemberOuterCap C c.val p) :
    ∃ (aCap : {x : ℝ // 0 < x}) (ρm : NNReal) (B : ℝ≥0∞) (Rsrc : ℝ),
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
  obtain ⟨aCap, ρm, B, Rsrc, hρm, hB, hRsrc, houter⟩ :=
    vacuumPlanar_outerAbsoluteBudgets_of_spatialInputs hexistence hparity K F c hc hsp
  refine ⟨aCap, ρm, B, Rsrc, hρm, hB, hRsrc, fun dOrd hdOrd => ?_⟩
  filter_upwards [houter dOrd hdOrd] with β hβ
  intro hβ' ξ hξ Q i z L T sites a ha
  obtain ⟨ho, hm, hs⟩ := hβ hβ' ξ hξ Q i z L T sites
  refine ⟨fun n root => ?_, (memberMarkedAbsoluteSeries_mono _ a aCap c ρm ha).trans hm, hs⟩
  exact (ENNReal.tsum_le_tsum fun j => memberMarkedPolynomialNorm_mono _ _ ha root).trans
    (ho n root)

end TiltedIsing.Impl.RG.Packet3

