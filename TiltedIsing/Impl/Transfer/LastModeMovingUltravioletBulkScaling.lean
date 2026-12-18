-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRegularError
import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputScaling
import Mathlib.Tactic

/-! # External-field scaling of the ultraviolet image -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter Grassmann
open scoped Classical ENNReal ComplexConjugate

private theorem movingSignedKernel_scale
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) :
    movingFirstStepSignedKernel Q D L M r sites member S =
      (r : ℂ) ^ S.card * movingFirstStepSignedKernel Q D L M 1 sites member S := by
  unfold movingFirstStepSignedKernel
  split_ifs with hS
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have hcard := congrArg Finset.card (firstTreeWindowLabels_image sites d S
      (firstTreePhysicalSupport_subset_window sites S hS.2))
    rw [Finset.card_image_of_injective _ (firstTreeWindowOutput_injective _ _)] at hcard
    let f (t : ℝ) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      (monomialBasis d).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) t
          (firstTreeWindowSite sites d) i)
    change initialEndpoint_supportSign sites S * (∑' i, f r i) =
      (r : ℂ) ^ S.card * (initialEndpoint_supportSign sites S * ∑' i, f 1 i)
    have hsum : (∑' i, f r i) = (r : ℂ) ^ S.card * ∑' i, f 1 i := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      have h := firstStepFamilyCanonicalSourceSeriesTerm_scale_coordinate
        Q L M D member (fun _ => 1) r (firstTreeWindowSite sites d) i U
      change U.card = S.card at hcard
      rw [hcard] at h
      exact h
    rw [hsum]
    ring
  · rw [mul_zero]

/-- Putting the external-field weight on the physical bulk row
multiplies an ordered row of degree `n + 2` by exactly that power.
Repeated occurrences are killed by the ordering sign. -/
theorem lastMode_movingPhysicalBulkRow_scale
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M r sites member) n q =
      (r : ℂ) ^ (n + 2) * torusFirstStepImagePhysicalBulkRow T y
        (movingFirstStepSignedKernel Q D L M 1 sites member) n q := by
  unfold torusFirstStepImagePhysicalBulkRow finiteVolumeRelativePeriodization
  rw [← tsum_mul_left]
  apply tsum_congr
  intro γ
  let x := finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, γ)
  let v (i : Fin (n + 2)) :=
    torusFirstStepImageOutputOccurrence (Fin.cons (α := fun _ => HexCoord) 0 x i, q.1 i)
  change (_ * initialEndpoint_orderedSupport _ v) = _ * (_ * initialEndpoint_orderedSupport _ v)
  by_cases hv : Function.Injective v
  · unfold initialEndpoint_orderedSupport
    rw [movingSignedKernel_scale Q L M D member r sites]
    have hcard : (@Finset.image _ _ (fun a b : FieldOccurrence => LinearOrder.toDecidableEq a b)
        v Finset.univ).card = n + 2 := by
      exact (@Finset.card_image_of_injective _ _ v
        (fun a b : FieldOccurrence => LinearOrder.toDecidableEq a b) Finset.univ hv).trans
          (Finset.card_univ.trans (Fintype.card_fin _))
    rw [hcard]
    ring
  · rw [initialEndpoint_orderedSupport_repeated _ _ hv, initialEndpoint_orderedSupport_repeated _ _ hv,
      mul_zero, mul_zero]

end TiltedIsing.Impl.Transfer
