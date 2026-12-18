-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTermBridge
import Mathlib.Tactic

/-! # The per-tuple bound with explicit per-index bounds (conditional on R6 only)

Composition of `torusFirstStep_tupleDifference_le_of_termBound` (R5 + R7) with the
per-index bound `torusFirstStep_permEntry_explicitBound` (premise `hterm` discharged for
every label set, with the explicit weights of step (f)): for an injective row `q` and a
regular tuple of planar lifts `P`,
`rate · ‖rowPhase · coefT − fibreSum‖ ≤ (r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · bound(S, ι)`,
with `bound = torusFirstStepPermEntryBound`. The only remaining premise beyond the data is
`hsum` (route step R6, absolute summability of the planar families). The analytic data are
a weighted pair-row bound `hW` at an exponent `aW ≥ 2c` and `rate ≤ e^{c √(n/(6C))}`.

Proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], not a source statement.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **`htuple`-shaped bound with explicit per-index bounds (premise `hsum`).** -/
theorem torusFirstStep_tupleDifference_le_explicit [LinearOrder FieldOccurrence]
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
    (∀ S ι, Summable fun w => ‖lam S w * entry S w ι‖) →
    rate * ‖rowPhase * torusFirstStepImageTupleCoefficient F β ξ hT D y
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
          (Finset.univ.image vT) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩‖ ≤
      ((r + 1).factorial : ℝ)⁻¹ * ∑ S, ∑ ι, ‖rowPhase * ΦT S‖ *
        torusFirstStepPermEntryBound T L M D y (p S) hi Cg u CgP uP c Wn n q ι := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase hsum
  exact torusFirstStep_tupleDifference_le_of_termBound F T hT hβ hξ Q L M D hprofile y hy0 hy1
    hy2 sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage rate hrate
    (fun S ι => torusFirstStepPermEntryBound T L M D y (p S) hi Cg u CgP uP c Wn n q ι) hsum
    (fun S ι E hE => torusFirstStep_permEntry_explicitBound F T hT L M D y hy0 hy1 hy2 (p S) hi
      hsmall18 Cg u W B hrep CgP uP WP BP hrepP n q rate hrate aW c Wn hc hca hW hrateN ι E hE)

end TiltedIsing.Impl.RG


/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_tupleDifference_le_explicit` — the data of
  `torusFirstStep_tupleDifference_le_of_termBound` without the bound family `B`, plus Gram
  representations (`hrep` torus at the mode lattice with character `τ_y⁻¹`, `hrepP`
  planar), `0 ≤ rate`, analytic data `0 ≤ c`, `2c ≤ aW`, `hW`, `rate ≤ e^{c√(n/(6C))}`.
  Premise (arrow): `hsum` (route step R6).
  Conclusion: `rate · ‖rowPhase · coefT − fibreSum‖ ≤
  (r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · torusFirstStepPermEntryBound … (p S) … ι`.
  The premise `hterm` of the composed helper is discharged by
  `torusFirstStep_permEntry_explicitBound`. No new constants.
-/
