-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBBF
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import TiltedIsing.Impl.RG.TorusFirstTreesSelectedSupportBound
import Mathlib.Tactic

/-! # Signed moving ultraviolet cumulants with all source labels -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- At any output coordinate, the source labels multiply the signed moving
cumulant by their exact source factors. The underlying covariance, spatial
ordering and output coordinate stay fixed (Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeSampled_sourceCumulant_factor
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2 * d))) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X (v : Fin r) (z : ℂ) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) out
      (torusFirstTreesInputPattern (p v)) z
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun v => X v (base (p v) * torusFirstTreesInputSourceFactor A (p v)))) =
      (∏ v, torusFirstTreesInputSourceFactor A (p v)) *
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => X v (base (p v)))) := by
  intro C X
  have h (v : Fin r) :
      X v (base (p v) * torusFirstTreesInputSourceFactor A (p v)) =
        torusFirstTreesInputSourceFactor A (p v) • X v (base (p v)) := by
    simp only [X, torusFirstTreesPhysicalSiteInput, smul_smul, mul_comm]
  simp_rw [h]
  rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]

/-- A term in the actual moving ultraviolet series has no source increment
unless a source edge occurs on its interacting or free-source inputs.
This locates a mark before the spatial or shell sums are taken
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeSampled_sourceCumulant_eq_zeroSource_of_disjoint
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2 * d)))
    (hA : ∀ e ∉ F, A e = 0)
    (hdisjoint : ∀ v, Disjoint (torusFirstTreesInputSourceEdges (p v)) F) :
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X (v : Fin r) (z : ℂ) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) out
      (torusFirstTreesInputPattern (p v)) z
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun v => X v (base (p v) * torusFirstTreesInputSourceFactor A (p v)))) =
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (fun v => X v (base (p v) * torusFirstTreesInputSourceFactor 0 (p v)))) := by
  intro C X
  have h (v : Fin r) : torusFirstTreesInputSourceFactor A (p v) =
      torusFirstTreesInputSourceFactor 0 (p v) := by
    have hd := hdisjoint v
    cases hp : p v with
    | inl P =>
      have hz (e : RGTorusEdgeOrbit T) (he : e ∈ P.val) : A e = 0 := by
        apply hA e
        intro hf
        rw [hp] at hd
        exact Finset.disjoint_left.mp hd he hf
      simp only [hp, torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
      exact Finset.prod_congr rfl (fun e he => by rw [hz e he, Pi.zero_apply])
    | inr e =>
      rw [hp] at hd
      exact (Finset.disjoint_left.mp hd (Finset.mem_singleton_self e.val) e.property).elim
  simp_rw [h]

set_option backward.isDefEq.respectTransparency false in
/-- The signed canonical BBF readout works at an arbitrary exterior
coordinate and with the original source factor on each input. The
determinants and the output signs are those of the physical moving
covariance (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeSampled_sourceCanonicalCoordinate_eq_bbfSum
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (rB rW : ℝ) {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {F : Finset (RGTorusEdgeOrbit T)} (label : Fin (r + 1) → TorusFirstTreesInput T F)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2 * d)))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (base : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hlabel : ∀ v, torusFirstTreesInputPattern (label v) =
      torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST S.family S.member y)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let words := firstTreePatchWord n
    let slot := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∀ v, base v ≠ 0 → (K v).det ≠ 0) →
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T S.family S.member y)
      (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (torusFirstTreesInputPattern (label v))
        (base v * torusFirstTreesInputSourceFactor A (label v)))) =
      (∏ v, torusFirstTreesInputSourceFactor A (label v)) *
        ((∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (base v / (K v).det)) *
          torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
            (fun j => (slot j).2) idx idx (e ∘ slot) U) := by
  intro n P ST K C e words slot idx hdet
  let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let phase v := (-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)
  let X v := torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (base v)
  have hX (v : Fin (r + 1)) : torusFirstTreesPhysicalSiteInput D y rB rW out
      (torusFirstTreesInputPattern (label v)) (base v * torusFirstTreesInputSourceFactor A (label v)) =
        torusFirstTreesInputSourceFactor A (label v) • X v := by
    rw [hlabel v]
    simp only [X, P, torusFirstTreesPhysicalSiteInput, smul_smul, mul_comm]
  simp_rw [hX]
  rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]
  have h := witnessMovingSiteCumulant_eq_smul_of_wordPhase D S.family S.member y rB rW out P ST phase
    (fun v => torusFirstStep_projectedWord_phase T L M (p v) (hi v)
      (torusFirstTreesPhysicalSiteVector T D y rB rW out)) base
  change _ * (monomialBasis d).coord U (gaussianCovarianceJointCumulant cov X) = _
  rw [h, torusFirstTrees_connectedCumulant_selectedColumns K _ base _ hdet,
    map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion e,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  simp only [phase, Finset.prod_mul_distrib, mul_assoc]
  rfl

end TiltedIsing.Impl.Transfer
