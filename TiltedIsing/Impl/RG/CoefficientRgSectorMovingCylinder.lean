-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorSourceCylinderOrientation
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # Finite-cylinder comparison at moving tuned weights -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge MeasureTheory Filter Topology
open scoped ENNReal

/-- The cylinder mass of a torus PMF is exactly the cylinder mass of
its lift to plane matchings (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalCylinderMass_eq_liftedMeasure {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (S : Finset HexVertex) (η : S → Fin 3) :
    coefficientRgCanonicalCylinderMass P S η =
      ((P.map fun M => Dimers.periodicMatchingToPlane
        (rgTorusPerfectMatchingToPeriodic M hi)).toMeasure).real
        {M | ∀ v : S, M.val v.val = η v} := by
  classical
  let f (M : RGTorusPerfectEdgeMatching T) :=
    Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)
  let E : Set PlaneHoneycombMatching := {M | ∀ v : S, M.val v.val = η v}
  have hE : MeasurableSet E := by
    have he : E = ⋂ v : S, {M : PlaneHoneycombMatching | M.val v.val = η v} := by
      ext M
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun v =>
      ((continuous_apply v.val).comp continuous_subtype_val).measurable
        (measurableSet_singleton _)
  have hor (M : RGTorusPerfectEdgeMatching T) :
      f M ∈ E ↔ coefficientRgTorusOrientationCylinder M S η := by
    change (∀ v : S, (rgTorusPerfectMatchingToPeriodic M hi).val v.val = η v) ↔ _
    simp only [rgTorusPerfectMatchingToPeriodic_orientation, coefficientRgTorusOrientationCylinder]
  change coefficientRgCanonicalCylinderMass P S η = ((P.map f).toMeasure E).toReal
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, hor, coefficientRgCanonicalCylinderMass,
    coefficientRgPMFEventMass]
  congr 1
  apply Finset.sum_congr (by ext M; simp)
  intro M _
  by_cases h : coefficientRgTorusOrientationCylinder M S η <;> simp [h]

/-- Compare the sector and canonical cylinder masses when their finite
source MGFs approximate one common value at each index. That value can
vary with the tuned weights (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCylinder_tendsto_of_commonSourceMgf
    {ι : Type} {l : Filter ι} {T U : ι → RGTorusShape}
    (P : ∀ k, PMF (RGTorusPerfectEdgeMatching (T k)))
    (Q : ∀ k, PMF (RGTorusPerfectEdgeMatching (U k)))
    (hiP : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v))
    (hiQ : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (U k).basis) v))
    (S : Finset HexVertex) (η : S → Fin 3)
    (L : ι → CoefficientRgFiniteSource (coefficientRgCylinderSourceEdges S η) → ℂ)
    {t m : ℝ} (ht : 0 < t) {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hP : ∀ᶠ k in l, ∀ A, ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf (P k) _ A - L k A‖ ≤ a k)
    (hQ : ∀ᶠ k in l, ∀ A, ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf (Q k) _ A - L k A‖ ≤ b k)
    (hlim : Tendsto (fun k => coefficientRgCanonicalCylinderMass (Q k) S η) l (𝓝 m)) :
    Tendsto (fun k => coefficientRgCanonicalCylinderMass (P k) S η) l (𝓝 m) := by
  let card := (coefficientRgCylinderSourceEdges S η).card
  have hdiff : ∀ᶠ k in l,
      |coefficientRgCanonicalCylinderMass (P k) S η -
        coefficientRgCanonicalCylinderMass (Q k) S η| ≤
        (2 : ℝ) ^ card * (a k + b k) / (Real.exp t - 1) ^ card := by
    filter_upwards [hP, hQ] with k hkP hkQ
    apply coefficientRgCanonicalCylinderMass_sub_le_of_sourceMgf (P k) (Q k)
      (hiP k) (hiQ k) S η ht
    intro A hA
    calc
      ‖coefficientRgPMFSourceMgf (P k) _ A - coefficientRgPMFSourceMgf (Q k) _ A‖
          ≤ ‖coefficientRgPMFSourceMgf (P k) _ A - L k A‖ +
            ‖coefficientRgPMFSourceMgf (Q k) _ A - L k A‖ :=
        by
          rw [norm_sub_rev (coefficientRgPMFSourceMgf (Q k) _ A) (L k A)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ a k + b k := add_le_add (hkP A hA) (hkQ A hA)
  have he : Tendsto (fun k => (2 : ℝ) ^ card * (a k + b k) / (Real.exp t - 1) ^ card)
      l (𝓝 0) := by
    simpa only [zero_add, mul_zero, zero_div] using
      ((ha.add hb).const_mul ((2 : ℝ) ^ card)).div_const ((Real.exp t - 1) ^ card)
  have hz := squeeze_zero' (Filter.Eventually.of_forall fun k =>
    abs_nonneg (coefficientRgCanonicalCylinderMass (P k) S η -
      coefficientRgCanonicalCylinderMass (Q k) S η)) hdiff he
  have hzero : Tendsto (fun k => coefficientRgCanonicalCylinderMass (P k) S η -
      coefficientRgCanonicalCylinderMass (Q k) S η) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hz)
  simpa only [sub_add_cancel, zero_add] using hzero.add hlim

end TiltedIsing.Impl.RG
