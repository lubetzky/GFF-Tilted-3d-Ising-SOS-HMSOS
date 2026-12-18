-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarSummable
import Mathlib.Tactic

/-! # The per-tuple marked bound with explicit per-index bounds

`torusFirstStep_tupleDifference_le_explicit` with its premise `hsum` (route step R6)
discharged by `torusFirstStep_principalFamily_summable` at the line-lift equivalence of
each flat index (`torusFirstStep_bbfLineLiftEquiv_exists`). For an injective row `q` and a
regular tuple of planar lifts `P` (charts injective, projected sizes `< c_* n`, planar sizes
`< n/(18C)`, the planar determinants nonzero, window labels of every output lift):
`rate · ‖rowPhase · coefT − fibreSum‖ ≤ (r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · bound(S, ι)`,
`bound = torusFirstStepPermEntryBound`, for every `0 ≤ rate ≤ e^{c √(n/(6C))}` with
`2c ≤ aW` and a weighted pair-row bound `hW` at `aW`.

Proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] (the `htuple` bound of the comparison contract before
the choice of `g`), not a source statement.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **R6: the planar families are absolutely summable.** For every label set `S` and flat
index `ι`, `w ↦ ‖λ(S, w) · Entry_P(S, w, ι)‖` is summable
(`torusFirstStep_principalFamily_summable` at the equivalence of
`torusFirstStep_bbfLineLiftEquiv_exists`). -/
theorem torusFirstStep_planarFamilies_summable [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (sites : ℕ ≃ HexCoord) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T n q))
    {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    (hsmall18 : ∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hdet1 : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (hdety : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (genW : ∀ x : Fin (n + 1) → rgPeriodLattice T.basis, Fin (n + 2) →
      Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image
        fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
          (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
            !q.1 j))))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hout : ∀ x j, firstTreeWindowOutput sites _ (genW x j) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))
    (himage : ∀ x, Finset.univ.image (genW x) = firstTreeWindowLabels sites _
      (Finset.univ.image fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j)))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP) :
    let vT := torusFirstStepImageRowGenerator T n q
    let outs (x : Fin (n + 1) → rgPeriodLattice T.basis) : Fin (n + 2) → FieldOccurrence :=
      fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j, !q.1 j)
    let dW x := firstTreeSupportWindowSize sites (Finset.univ.image (outs x))
    let p (S : Finset (Fin (r + 1))) (v : Fin (r + 1)) : FirstTreeCanonicalInput :=
      (P v, decide (v ∈ S))
    let nS S v := (firstTreeCanonicalInputData L M (p S v)).1
    let Sz S (Z : Fin (r + 1) → rgPeriodLattice T.basis) v :=
      (firstTreeCanonicalInputData L M (p S v)).2.2.translate (Z v).val
    let eW S Z (d : ℕ) := firstTreePatchConvolutionVector (Sz S Z) D.cutoff D.profile.toFun
      D.cutoff.d.val 1 (firstTreeWindowSite sites d)
    let words S := firstTreePatchWord (nS S)
    let label S := firstTreeInputSlotLabel (words S)
    let idx S := firstTreePatchSlotIndex (nS S)
    let ΦP S := ∏ v, firstTreeCanonicalWordPhase L M (p S v) *
      (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p S v) /
        (selectedPatchMatrix (firstTreeCanonicalInputData L M (p S v)).2.2 D.cutoff.weights).det)
    let lam S (w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (n + 1) → rgPeriodLattice T.basis)) :=
      ((∏ j, torusFirstStepImageTwist T y n q.1 j (w.2 j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) * ΦP S
    let entry S (w : (Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (n + 1) → rgPeriodLattice T.basis)) ι :=
      torusFirstStepBBFPermEntry (firstTreePatchCovariance (Sz S w.1) D.cutoff)
        (firstTreeInputWordFamily (words S)) (fun j => (label S j).2) (idx S) (idx S)
        (eW S w.1 (dW w.2) ∘ label S) (genW w.2) ι
    let ST S v := torusFirstStepCanonicalProjectedPatch T L M (p S v) (hi v)
    let K S v := rgTorusPatchMatrix (ST S v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let CT S := torusFirstTreesSelectedCovariance (K S)
      (torusFirstTreesPhysicalPatchCovariance (ST S) D.cutoff y)
    let eT S := torusFirstTreesTransformExternal (K S)
      (torusFirstTreesPhysicalExternalVector (ST S) D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
    let ΦT S := ∏ v, ((-1 : ℂ) ^ nS S v * firstTreeCanonicalWordPhase L M (p S v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
        firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p S v)) / (K S v).det)
    let entryT S ι := torusFirstStepBBFPermEntry (CT S) (firstTreeInputWordFamily (words S))
      (fun j => (label S j).2) (idx S) (idx S) (eT S ∘ label S) vT ι
    let rowPhase := torusFirstStepImageTorusRowPhase T y n q
    ∀ S ι, Summable fun w => ‖lam S w * entry S w ι‖ := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase S ι
  let role := firstTreeChoiceRole (fun j => (label S j).2) ι.1.val
  let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (words S))
    (firstTreeBalancedRoleEnum role ι.1.property)
  obtain ⟨E, hE⟩ := torusFirstStep_bbfLineLiftEquiv_exists T (nS S) a
    (fun i => idx S (firstTreeRoleBlackSlot role ι.1.property i))
    (fun i => idx S (firstTreeRoleWhiteSlot role ι.1.property i))
    (fun i => firstTreePatchEnum_slotIndex_fst (nS S) _)
    (fun i => firstTreePatchEnum_slotIndex_fst (nS S) _)
    (fun j => label S (firstTreeRoleExternalSlot role ι.1.property j))
    ι.2.1.val ι.2.1.property ι.2.2.1.val (Finset.mem_filter.mp ι.2.2.1.property).2 ι.2.2.2
  have H := torusFirstStep_principalFamily_summable F T hT Q L M D hprofile y hy0 hy1 hy2 (p S) hi
    hsmall18 Cg u W B hrep CgP uP WP BP hrepP ι.1.val ι.1.property a ι.2.1.val ι.2.1.property
    ι.2.2.1.val n q hq sites dW genW hgenW hout ι.2.2.2 E hE
  refine H.congr fun w => ?_
  refine congrArg norm ?_
  symm
  dsimp only
  rw [finset_univ_image_comp_equiv]
  rfl

/-- **The per-tuple marked bound with explicit per-index bounds (no summability
premise).** -/
theorem torusFirstStep_tupleDifference_le_explicitBound [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (sites : ℕ ≃ HexCoord) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T n q))
    {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    (hsmall18 : ∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hdet1 : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (hdety : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (genW : ∀ x : Fin (n + 1) → rgPeriodLattice T.basis, Fin (n + 2) →
      Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image
        fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
          (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
            !q.1 j))))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hout : ∀ x j, firstTreeWindowOutput sites _ (genW x j) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))
    (himage : ∀ x, Finset.univ.image (genW x) = firstTreeWindowLabels sites _
      (Finset.univ.image fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j)))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    (rate : ℝ) (hrate : 0 ≤ rate)
    (aW c Wn : ℝ) (hc : 0 ≤ c) (hca : 2 * c ≤ aW)
    (hW : ∀ b w : HexCoord,
      Summable (fun γ : torusFirstStepModePeriodLattice T =>
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ : torusFirstStepModePeriodLattice T,
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖ ≤ Wn)
    (hrateN : rate ≤ Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) :
    let vT := torusFirstStepImageRowGenerator T n q
    let outs (x : Fin (n + 1) → rgPeriodLattice T.basis) : Fin (n + 2) → FieldOccurrence :=
      fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j, !q.1 j)
    let dW x := firstTreeSupportWindowSize sites (Finset.univ.image (outs x))
    let p (S : Finset (Fin (r + 1))) (v : Fin (r + 1)) : FirstTreeCanonicalInput :=
      (P v, decide (v ∈ S))
    let nS S v := (firstTreeCanonicalInputData L M (p S v)).1
    let Sz S (Z : Fin (r + 1) → rgPeriodLattice T.basis) v :=
      (firstTreeCanonicalInputData L M (p S v)).2.2.translate (Z v).val
    let eW S Z (d : ℕ) := firstTreePatchConvolutionVector (Sz S Z) D.cutoff D.profile.toFun
      D.cutoff.d.val 1 (firstTreeWindowSite sites d)
    let words S := firstTreePatchWord (nS S)
    let label S := firstTreeInputSlotLabel (words S)
    let idx S := firstTreePatchSlotIndex (nS S)
    let ΦP S := ∏ v, firstTreeCanonicalWordPhase L M (p S v) *
      (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p S v) /
        (selectedPatchMatrix (firstTreeCanonicalInputData L M (p S v)).2.2 D.cutoff.weights).det)
    let lam S (w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (n + 1) → rgPeriodLattice T.basis)) :=
      ((∏ j, torusFirstStepImageTwist T y n q.1 j (w.2 j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) * ΦP S
    let entry S (w : (Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (n + 1) → rgPeriodLattice T.basis)) ι :=
      torusFirstStepBBFPermEntry (firstTreePatchCovariance (Sz S w.1) D.cutoff)
        (firstTreeInputWordFamily (words S)) (fun j => (label S j).2) (idx S) (idx S)
        (eW S w.1 (dW w.2) ∘ label S) (genW w.2) ι
    let ST S v := torusFirstStepCanonicalProjectedPatch T L M (p S v) (hi v)
    let K S v := rgTorusPatchMatrix (ST S v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let CT S := torusFirstTreesSelectedCovariance (K S)
      (torusFirstTreesPhysicalPatchCovariance (ST S) D.cutoff y)
    let eT S := torusFirstTreesTransformExternal (K S)
      (torusFirstTreesPhysicalExternalVector (ST S) D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
    let ΦT S := ∏ v, ((-1 : ℂ) ^ nS S v * firstTreeCanonicalWordPhase L M (p S v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
        firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p S v)) / (K S v).det)
    let entryT S ι := torusFirstStepBBFPermEntry (CT S) (firstTreeInputWordFamily (words S))
      (fun j => (label S j).2) (idx S) (idx S) (eT S ∘ label S) vT ι
    let rowPhase := torusFirstStepImageTorusRowPhase T y n q
    rate * ‖rowPhase * torusFirstStepImageTupleCoefficient F β ξ hT D y
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
          (Finset.univ.image vT) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩‖ ≤
      ((r + 1).factorial : ℝ)⁻¹ * ∑ S, ∑ ι, ‖rowPhase * ΦT S‖ *
        torusFirstStepPermEntryBound T L M D y (p S) hi Cg u CgP uP c Wn n q ι := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase
  exact torusFirstStep_tupleDifference_le_explicit F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
    sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
    CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN
    (torusFirstStep_planarFamilies_summable F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
      sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
      CgP uP WP BP hrepP)

end TiltedIsing.Impl.RG

/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_tupleDifference_le_explicitBound` — data: `F`, `T ∈ F.tori`,
  `β ∈ F.betaRange`, `ξ ∈ F.parameterRange`, certificate `Q`, `L, M`, cutoff `D` with the
  first profile, unit twists `y`, an injective row `q`, planar lifts `P v` of a regular tuple
  (`hchart`, `hi`, projected size `< c_* n`, planar size `< n/(18C)`), `hdet1`, `hdety`,
  window labels `genW` (`hgenW`, `hout`, `himage`), Gram representations (torus `hrep` at
  the mode lattice with character `τ_y⁻¹`; planar `hrepP`), `0 ≤ rate`, `0 ≤ c`,
  `2c ≤ aW`, `hW` (weighted pair rows at `aW`, bound `Wn`), `rate ≤ e^{c√(n/(6C))}`.
  Conclusion: `rate · ‖rowPhase · coefT(⟨r, inl ∘ proj P⟩, image vT) − fibreSum(q, …)‖ ≤
  (r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · torusFirstStepPermEntryBound T L M D y (p S) hi
  Cg u CgP uP c Wn n q ι`. No premise beyond the data (no `hsum`, no `hterm`).
  Quantifier order: all data first; constants `c, aW, Wn` and the Gram data are free.
-/


