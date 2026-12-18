-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusTupleExpansion
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFatTransformationKernel
import Mathlib.Tactic

/-! # The torus side of a regular tuple in permutation form

Part of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). For a regular source-free torus tuple
`⟨r, v ↦ Sum.inl (proj P_v)⟩` and distinct generators `vT` (the legs of a row), the
tuple coefficient times `(r + 1)!` is the sum over the label sets `S ⊆ Fin (r + 1)` of
the canonical torus phase-coefficient product `ΦT(S)` times the BBF coordinate sum in
permutation form (`torusFirstStepBBFCoordinatePermSum`) at the labels `vT`.

The torus determinant hypothesis `hdetT` (nonvanishing of the transported patch
matrices where the coefficient does not vanish) is a premise; it is discharged from the
planar determinant hypothesis by the gauge factorization
(`torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small`) in a separate lemma.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **R4: the torus tuple coefficient in permutation form.** See the module docstring. -/
theorem torusFirstStep_tupleCoefficient_eq_sum_permSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    {m : ℕ} (vT : Fin m → Fin (2 * torusFirstStepSiteCount T)) (hvT : Function.Injective vT)
    (hdetT : ∀ (S : Finset (Fin (r + 1))) (v : Fin (r + 1)),
      (-1 : ℂ) ^ rgPlanarPatternSize (P v) *
          firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (P v, decide (v ∈ S)) ≠ 0 →
        (rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (P v, decide (v ∈ S))
          (hi v)) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)).det ≠ 0) :
    torusFirstStepImageTupleCoefficient F β ξ hT D y
        ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
        (Finset.univ.image vT) * ((r + 1).factorial : ℂ) =
      ∑ S : Finset (Fin (r + 1)),
        let p (v : Fin (r + 1)) : FirstTreeCanonicalInput := (P v, decide (v ∈ S))
        let n v := (firstTreeCanonicalInputData L M (p v)).1
        let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
        let K v := rgTorusPatchMatrix (ST v)
          (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
        let C := torusFirstTreesSelectedCovariance K
          (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        let e := torusFirstTreesTransformExternal K
          (torusFirstTreesPhysicalExternalVector ST D y (1 / Real.sqrt D.cutoff.d.1)
            (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
        let words := firstTreePatchWord n
        let label := firstTreeInputSlotLabel words
        let idx := firstTreePatchSlotIndex n
        (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
            (((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
              firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)) *
          torusFirstStepBBFCoordinatePermSum C (firstTreeInputWordFamily words)
            (fun j => (label j).2) idx idx (e ∘ label) vT := by
  rw [torusFirstStep_tupleCoefficient_eq_sum_labelSets F T hT hβ hξ Q D y P hchart hi hsmall]
  refine Finset.sum_congr rfl fun S _ => ?_
  have H := torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase T L M D y
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    (fun v => (P v, decide (v ∈ S)))
    (fun v => (-1 : ℂ) ^ rgPlanarPatternSize (P v) *
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (P v, decide (v ∈ S)))
    hi (Finset.univ.image vT) (hdetT S)
  dsimp only at H
  dsimp only
  rw [H, torusFirstStepBBFCoordinateSum_eq_permSum _ _ _ _ _ _ vT hvT]

/-- **The torus determinant from the planar one.** On a regular canonical input, the
transported torus patch matrix is the planar selected matrix conjugated by unit
diagonal gauges, so it is invertible when the planar one is. -/
theorem torusFirstStep_projectedCanonicalPatch_det_ne_zero_of_planar
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (hdet : (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 w).det ≠ 0) :
    (rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M p hi)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0 := by
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M p hi hsmall
    w y hy₀ hy₁ hy₂
  dsimp only at hK
  have hg (z : HexCoord) : rgTorusLocalTwistGauge y z ≠ 0 := by
    intro h0
    have h1 := rgTorusLocalTwistGauge_norm_eq_one y z hy₁ hy₂
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hm : torusFirstStepModeGauge y ≠ 0 := by
    have h := hg (0, 1)
    simpa [rgTorusLocalTwistGauge] using h
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero ?_ hdet) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (inv_ne_zero hm) (inv_ne_zero (hg _))
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs
    · exact one_ne_zero
    · exact hg _

/-- **R4 with the planar determinant hypothesis.** As
`torusFirstStep_tupleCoefficient_eq_sum_permSum`, with `hdetT` discharged from the
planar determinant hypothesis at the twist `y` (the form supplied by the planar slice)
and the regular size bound `< n/(18C)`. -/
theorem torusFirstStep_tupleCoefficient_eq_sum_permSum_of_planarDet
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    (hsmall18 : ∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {m : ℕ} (vT : Fin m → Fin (2 * torusFirstStepSiteCount T)) (hvT : Function.Injective vT)
    (hdetP : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0) :
    torusFirstStepImageTupleCoefficient F β ξ hT D y
        ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
        (Finset.univ.image vT) * ((r + 1).factorial : ℂ) =
      ∑ S : Finset (Fin (r + 1)),
        let p (v : Fin (r + 1)) : FirstTreeCanonicalInput := (P v, decide (v ∈ S))
        let n v := (firstTreeCanonicalInputData L M (p v)).1
        let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
        let K v := rgTorusPatchMatrix (ST v)
          (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
        let C := torusFirstTreesSelectedCovariance K
          (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        let e := torusFirstTreesTransformExternal K
          (torusFirstTreesPhysicalExternalVector ST D y (1 / Real.sqrt D.cutoff.d.1)
            (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
        let words := firstTreePatchWord n
        let label := firstTreeInputSlotLabel words
        let idx := firstTreePatchSlotIndex n
        (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
            (((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
              firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)) *
          torusFirstStepBBFCoordinatePermSum C (firstTreeInputWordFamily words)
            (fun j => (label j).2) idx idx (e ∘ label) vT :=
  torusFirstStep_tupleCoefficient_eq_sum_permSum F T hT hβ hξ Q D y L M P hchart hi hsmall vT hvT
    fun S v hc => torusFirstStep_projectedCanonicalPatch_det_ne_zero_of_planar F T hT L M
      (P v, decide (v ∈ S)) (hi v) (hsmall18 v) D.cutoff.weights y hy₀ hy₁ hy₂
      (hdetP _ (right_ne_zero_of_mul hc))

end TiltedIsing.Impl.RG

/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_tupleCoefficient_eq_sum_permSum` (R4) — for planar lifts `P v` with
  injective lift chart (`hchart`), embedded support (`hi`) and projected size
  `< c_* n` (`hsmall`), distinct generators `vT` (`hvT`) and the torus determinant
  hypothesis `hdetT`:
  `coefT(⟨r, inl ∘ proj P⟩, image vT) · (r+1)! = Σ_S ΦT(S) · PermSum(C_S, words_S, …, vT)`,
  `ΦT(S) = ∏_v (-1)^{n_v} φ(p_v) · ((-1)^{|P_v|} coef_y(p_v) / det K_v)`,
  `p_v = (P_v, v ∈ S)`. Chains `torusFirstStep_tupleCoefficient_eq_sum_labelSets`,
  `…_coordinate_eq_bbfSum_canonicalPhase` and `torusFirstStepBBFCoordinateSum_eq_permSum`.
  No constants.
* `torusFirstStep_projectedCanonicalPatch_det_ne_zero_of_planar` — on a regular canonical
  input (`hi`, size `< n/(18C)`) and unit twists, `det K ≠ 0` from `det M ≠ 0` (gauge
  factorization `K = diag gB · M · diag gW`, `|gB| = |gW| = 1`).
* `torusFirstStep_tupleCoefficient_eq_sum_permSum_of_planarDet` — R4 with `hdetT`
  discharged from the planar determinant hypothesis `hdetP` at the twist `y` (the
  form of the planar slice's `∀ twist` clause) and the size bound `hsmall18`.
-/
