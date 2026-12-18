-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusTupleExpansion
public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarFibre
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # The BBF permutation sum on one flat index; the planar side at window labels

Part of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).

* `TorusFirstStepBBFPermIndex`, `torusFirstStepBBFPermEntry`,
  `torusFirstStepBBFCoordinatePermSum_eq_sum_entry`: the permutation form of the BBF
  coordinate sum (`torusFirstStepBBFCoordinatePermSum`) is ONE finite sum over the
  dependent index (balanced choice, spanning tree, compatible history, bijection `σ` of
  the external slots with the labels). The index depends only on the occurrence family
  and the colours, which are the same on the torus and on the planar side.
* `torusFirstStep_liftedBBFSum_eq_sum_permEntry`: the lifted bulk BBF expression of a
  reference tuple at window labels `genW` of its outputs is its ordering, support and
  phase-coefficient prefactor times the flat permutation sum at `genW`.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The flat index of the permutation form of the BBF coordinate sum. -/
abbrev TorusFirstStepBBFPermIndex
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) (M : ℕ) :=
  Σ P : {P : Finset (Fin N) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {k // k ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex} ×
        (Fin (firstTreeRoleCount role .external) ≃ Fin M)

/-- The summand of the permutation form at one flat index. -/
@[expose] noncomputable def torusFirstStepBBFPermEntry
    {V : Type*} [Fintype V] [LinearOrder V] {N m d M : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin M → Fin (2 * d))
    (i : TorusFirstStepBBFPermIndex a colour M) : ℂ :=
  let role := firstTreeChoiceRole colour i.1.val
  let h := i.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
  let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role h) (w ∘ firstTreeRoleWhiteSlot role h)
  let external := e ∘ firstTreeRoleExternalSlot role h
  torusFirstStepBBFCoordinateSummand f C' external (Finset.univ.image v) i.2.1.val
    i.2.2.1.val (v ∘ i.2.2.2)

/-- The permutation form is one finite sum over the flat index. -/
theorem torusFirstStepBBFCoordinatePermSum_eq_sum_entry
    {V : Type*} [Fintype V] [LinearOrder V] {N m d M : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin M → Fin (2 * d)) :
    torusFirstStepBBFCoordinatePermSum C a colour b w e v =
      ∑ i, torusFirstStepBBFPermEntry C a colour b w e v i := by
  unfold torusFirstStepBBFCoordinatePermSum
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fintype.sum_sigma, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  rw [Fintype.sum_prod_type, ← Finset.sum_attach]
  rfl

/-- **The lifted bulk BBF expression at window labels, in permutation form.** For
distinct physical outputs `v` with window labels `genW` (`hout`, `himage`, as supplied
by `firstTreeWindowLabels_exist`), the lifted BBF expression of a reference tuple `i`
at the shifts `z` is the prefactor (ordering sign of the window outputs, ordering sign
of the window tuple, `1/(r+1)!`, phases and coefficients over determinants) times the
flat permutation sum at the labels `genW`. -/
theorem torusFirstStep_liftedBBFSum_eq_sum_permEntry
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {k : ℕ} (v : Fin k → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (z : Fin (i.1 + 1) → HexCoord)
    (genW : Fin k → Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image v)))
    (hgenW : Function.Injective genW)
    (hout : ∀ j, firstTreeWindowOutput sites _ (genW j) = v j)
    (himage : Finset.univ.image genW =
      firstTreeWindowLabels sites (firstTreeSupportWindowSize sites (Finset.univ.image v))
        (Finset.univ.image v)) :
    let d := firstTreeSupportWindowSize sites (Finset.univ.image v)
    let p := i.2
    let S := fun j => (firstTreeCanonicalInputData L M (p j)).2.2.translate (z j)
    let e := firstTreePatchConvolutionVector S D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites d)
    let words := firstTreePatchWord (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    torusFirstStepBulkLiftedBBFSum Q D L M sites v i z =
      (initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites d (Finset.univ.image genW)) *
          (((i.1 + 1).factorial : ℂ)⁻¹) *
          (∏ j, firstTreeCanonicalWordPhase L M (p j) *
            (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p j) /
              (selectedPatchMatrix (firstTreeCanonicalInputData L M (p j)).2.2
                D.cutoff.weights).det))) *
        ∑ ι, torusFirstStepBBFPermEntry (firstTreePatchCovariance S D.cutoff)
          (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (e ∘ label) genW ι := by
  intro d p S e words label idx
  have hv : firstTreeWindowOutput sites d ∘ genW = v := funext hout
  have hsign := initialEndpoint_supportSign_of_windowLabels sites v genW himage
  unfold torusFirstStepBulkLiftedBBFSum
  dsimp only
  rw [hv, ← hsign, ← torusFirstStepBBFCoordinatePermSum_eq_sum_entry,
    ← torusFirstStepBBFCoordinateSum_eq_permSum _ _ _ _ _ _ genW hgenW, himage,
    torusFirstStep_bbfCoordinateSum_eq_tsum]

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `TorusFirstStepBBFPermIndex`, `torusFirstStepBBFPermEntry`,
  `torusFirstStepBBFCoordinatePermSum_eq_sum_entry` — `PermSum = Σ_ι Entry ι` over the
  flat dependent index (choice, tree, history, bijection). No premises, no constants.
* `torusFirstStep_liftedBBFSum_eq_sum_permEntry` — for outputs `v` with window labels
  `genW` (injective, `hout`, `himage`):
  `liftedBBFSum(v, i, z) = (oS(wO ∘ genW) · oS(wT(image genW)) · (r+1)!⁻¹ · ΦP(i)) ·
  Σ_ι Entry(C_z, words, …, e_z ∘ label, genW, ι)`. No constants.
-/
