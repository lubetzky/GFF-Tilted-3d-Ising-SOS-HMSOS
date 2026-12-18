-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTupleFinal
import Mathlib.Tactic

/-! # The marked majorant `g` of the comparison contract and the per-tuple bound `htuple`

`torusFirstStepTupleMarkedMajorant` is the right-hand side of
`torusFirstStep_tupleDifference_le_explicitBound` folded into one definition. The support
function `torusFirstStepImageMarkedG` of the comparison contract is, on a source-free tuple
whose patterns are all below the planar-lift threshold `c_* n` and below `n/(18C)`, the
supremum over the orderings `q` of an output set `U` of the majorant at the chosen planar
lifts; it vanishes on the other tuples. `torusFirstStep_imageMarkedG_htuple` is the premise
`htuple` of the comparison contract for this `g`, at every threshold `aT ≤ min(c_*, (18C)⁻¹)`
and every rate `0 ≤ rate ≤ e^{c √(n/(6C))}` with `2c ≤ aW`.

Proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] (the termwise torus–planar comparison of a regular
tuple), not a source statement.
-/

public section
open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The right-hand side of `torusFirstStep_tupleDifference_le_explicitBound`:
`(r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · torusFirstStepPermEntryBound(S, ι)`. -/
@[expose] noncomputable def torusFirstStepTupleMarkedMajorant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ) (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    ℝ :=
  let p (S : Finset (Fin (r + 1))) (v : Fin (r + 1)) : FirstTreeCanonicalInput :=
    (P v, decide (v ∈ S))
  let nS S v := (firstTreeCanonicalInputData L M (p S v)).1
  let ST S v := torusFirstStepCanonicalProjectedPatch T L M (p S v) (hi v)
  let K S v := rgTorusPatchMatrix (ST S v)
    (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let ΦT S := ∏ v, ((-1 : ℂ) ^ nS S v * firstTreeCanonicalWordPhase L M (p S v)) *
    (((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p S v)) / (K S v).det)
  let rowPhase := torusFirstStepImageTorusRowPhase T y n q
  ((r + 1).factorial : ℝ)⁻¹ * ∑ S, ∑ ι, ‖rowPhase * ΦT S‖ *
    torusFirstStepPermEntryBound T L M D y (p S) hi Cg u CgP uP c Wn n q ι

/-- **The per-tuple marked bound, folded.** `torusFirstStep_tupleDifference_le_explicitBound`
with its right-hand side written as `torusFirstStepTupleMarkedMajorant`. -/
theorem torusFirstStep_tupleDifference_le_majorant [LinearOrder FieldOccurrence]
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
    rate * ‖torusFirstStepImageTorusRowPhase T y n q * torusFirstStepImageTupleCoefficient F β ξ hT D y
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
          (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩‖ ≤
      torusFirstStepTupleMarkedMajorant Q T L M D y P hi Cg u CgP uP c Wn n q :=
  torusFirstStep_tupleDifference_le_explicitBound F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
    sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
    CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN

/-- The torus pattern of a source-free input (`E = ∅` has no source edge). -/
@[expose] def torusFirstStepSourceFreePattern {T : RGTorusShape} :
    TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) → RGTorusPattern T
  | Sum.inl P => P
  | Sum.inr e => absurd e.2 (Finset.notMem_empty _)

theorem torusFirstStepSourceFreePattern_spec {T : RGTorusShape}
    (x : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
    x = Sum.inl (torusFirstStepSourceFreePattern x) := by
  rcases x with P | e
  · rfl
  · exact absurd e.2 (Finset.notMem_empty _)

/-- **The marked support function `g` of the comparison contract.** On a source-free
tuple all of whose patterns are below `c_* n` and below `n/(18C)`, the supremum over the
injective orderings `q` of `U` of the marked majorant at the chosen planar lifts; `0`
otherwise. -/
@[expose] noncomputable def torusFirstStepImageMarkedG
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (Cg u CgP uP c Wn : ℝ)
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : ℝ≥0∞ :=
  if h : ∀ v, (rgTorusPatternSize (torusFirstStepSourceFreePattern (p.2 v)) : ℝ) <
      F.cstar * ((T.scale : ℕ) : ℝ) ∧
      (rgTorusPatternSize (torusFirstStepSourceFreePattern (p.2 v)) : ℝ) <
        (18 * F.shapeConstant)⁻¹ * ((T.scale : ℕ) : ℝ) then
    ⨆ (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
      (_ : Function.Injective (torusFirstStepImageRowGenerator T m q))
      (_ : Finset.univ.image (torusFirstStepImageRowGenerator T m q) = U),
      ENNReal.ofReal (torusFirstStepTupleMarkedMajorant Q T L M D y
        (fun v => F.planarLift T hT (torusFirstStepSourceFreePattern (p.2 v)) (h v).1)
        (fun v => torusFirstTrees_canonicalLift_injective F T hT
          ⟨torusFirstStepSourceFreePattern (p.2 v), (h v).1⟩) Cg u CgP uP c Wn m q)
  else 0

/-- **`htuple` for the marked support function.** For every threshold
`aT ≤ min (c_*, (18 C)⁻¹)`, every injective row `q`, every source-free tuple `p` that is not
large at `aT`, and every rate `0 ≤ rate ≤ e^{c √(n/(6C))}` with `2c ≤ aW`:
`rate · ‖rowPhase · coefT(p) − fibreSum(p)‖ ≤ g p (image q)`. -/
theorem torusFirstStep_imageMarkedG_htuple [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (sites : ℕ ≃ HexCoord)
    (hdet1 : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (hdety : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights y p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    (aW c Wn : ℝ) (hc : 0 ≤ c) (hca : 2 * c ≤ aW)
    (hW : ∀ b w : HexCoord,
      Summable (fun γ : torusFirstStepModePeriodLattice T =>
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ : torusFirstStepModePeriodLattice T,
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖ ≤ Wn)
    (aT : ℝ) (haT : aT ≤ F.cstar) (haT18 : aT ≤ (18 * F.shapeConstant)⁻¹)
    (rate : ℝ) (hrate : 0 ≤ rate)
    (hrateN : rate ≤ Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) :
    ∀ n q, Function.Injective (torusFirstStepImageRowGenerator T n q) →
      ∀ p, ¬ torusFirstStepImageTorusLarge T aT p →
      ENNReal.ofReal (rate *
        ‖torusFirstStepImageTorusRowPhase T y n q *
            torusFirstStepImageTupleCoefficient F β ξ hT D y p
              (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) -
          torusFirstStepImageBulkFibreSum Q D L M sites T y n q p‖) ≤
        torusFirstStepImageMarkedG F T hT Q L M D y Cg u CgP uP c Wn p
          (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) := by
  intro n q hq p hlarge
  obtain ⟨r, pp⟩ := p
  let P' (v : Fin (r + 1)) := torusFirstStepSourceFreePattern (pp v)
  have hscale : (0 : ℝ) ≤ ((T.scale : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlt (v : Fin (r + 1)) : (rgTorusPatternSize (P' v) : ℝ) < aT * ((T.scale : ℕ) : ℝ) := by
    by_contra hge
    exact hlarge ⟨v, P' v, torusFirstStepSourceFreePattern_spec (pp v), not_lt.mp hge⟩
  have hcond (v : Fin (r + 1)) : (rgTorusPatternSize (P' v) : ℝ) <
      F.cstar * ((T.scale : ℕ) : ℝ) ∧
      (rgTorusPatternSize (P' v) : ℝ) < (18 * F.shapeConstant)⁻¹ * ((T.scale : ℕ) : ℝ) :=
    ⟨(hlt v).trans_le (mul_le_mul_of_nonneg_right haT hscale),
      (hlt v).trans_le (mul_le_mul_of_nonneg_right haT18 hscale)⟩
  let Pl (v : Fin (r + 1)) := F.planarLift T hT (P' v) (hcond v).1
  have hi (v : Fin (r + 1)) : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (Pl v) : Set HexVertex) :=
    torusFirstTrees_canonicalLift_injective F T hT ⟨P' v, (hcond v).1⟩
  have hproj (v : Fin (r + 1)) :
      torusFirstTrees_projectPlanarPattern T (Pl v) (hi v) = P' v :=
    torusFirstTrees_project_canonicalLift F T hT ⟨P' v, (hcond v).1⟩
  have hsize (v : Fin (r + 1)) : rgPlanarPatternSize (Pl v) = rgTorusPatternSize (P' v) :=
    (F.planarLift_size T hT (P' v) (hcond v).1).symm
  have hsmall18 (v : Fin (r + 1)) :
      (rgPlanarPatternSize (Pl v) : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    rw [hsize v]
    exact (hcond v).2
  have hsmall (v : Fin (r + 1)) :
      (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (Pl v) (hi v)) : ℝ) <
        F.cstar * (T.scale : ℝ) := by
    rw [hproj v]
    exact (hcond v).1
  have hchart (v : Fin (r + 1)) := (torusFirstStep_regularPlanar_supportInjective F T hT (Pl v)
    (hsmall18 v)).1
  -- window labels of every output lift
  have hlab (x : Fin (n + 1) → rgPeriodLattice T.basis) :=
    firstTreeWindowLabels_exist sites (fun j => firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j)) (torusFirstStep_liftedOutputs_injective T n q hq x) (by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      unfold firstTreePlanarOccurrence
      split <;> simp)
  choose genW hgenW hout himage using hlab
  have hbound := torusFirstStep_tupleDifference_le_majorant F T hT hβ hξ Q L M D hprofile y
    hy0 hy1 hy2 sites n q hq Pl hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage
    Cg u W B hrep CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN
  have heq : (⟨r, pp⟩ : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) =
      ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (Pl v) (hi v))⟩ := by
    refine congrArg (Sigma.mk r) (funext fun v => ?_)
    rw [hproj v]
    exact torusFirstStepSourceFreePattern_spec (pp v)
  have hge : ENNReal.ofReal (torusFirstStepTupleMarkedMajorant Q T L M D y Pl hi
      Cg u CgP uP c Wn n q) ≤
      torusFirstStepImageMarkedG F T hT Q L M D y Cg u CgP uP c Wn ⟨r, pp⟩
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) := by
    unfold torusFirstStepImageMarkedG
    rw [dif_pos hcond]
    exact le_iSup_of_le n (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le rfl le_rfl)))
  refine le_trans ?_ hge
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hbound

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStep_tupleDifference_le_majorant` — the hypotheses of
  `torusFirstStep_tupleDifference_le_explicitBound`, unchanged and in the same order; the
  conclusion is the same inequality with its right-hand side folded into
  `torusFirstStepTupleMarkedMajorant` (definitional, `rfl`-level). No premise added.
* `torusFirstStepImageMarkedG` — data `F, T, hT, Q, L, M, D, y` and the constants
  `Cg u CgP uP c Wn`; `g p U = ⨆_{m, q injective, image q = U} ofReal (majorant)` at the planar
  lifts `F.planarLift` of the patterns of `p` when every pattern has size `< c_* n` and
  `< n/(18 C)`, else `0`. It does not depend on `aT, cc, s, rate`.
* `torusFirstStep_imageMarkedG_htuple` — quantifier order: data, `hdet1, hdety`, torus Gram
  `hrep` (constant `Cg`, parameter `u`), planar Gram `hrepP`, `aW c Wn` with `0 ≤ c`, `2c ≤ aW`,
  rows `hW`, `aT ≤ c_*`, `aT ≤ (18 C)⁻¹`, `0 ≤ rate ≤ e^{c √(n/(6C))}`; then `∀ n q`, injective,
  `∀ p` not large at `aT`. Premises discharged inside: `hi` and `hproj` from
  `torusFirstTrees_canonicalLift_injective` and `torusFirstTrees_project_canonicalLift`; `hchart`
  from `torusFirstStep_regularPlanar_supportInjective`; sizes from `planarLift_size` and
  `¬ large`; window labels from `firstTreeWindowLabels_exist` and
  `torusFirstStep_liftedOutputs_injective`. The remaining premises are provided by the planar
  slice, the Gram nodes and `torusFirstStep_fastPairImage_weightedRow` in
  `torusFirstStep_commonBBFImageIdentification_of_node_markedRootedBound`.
-/
