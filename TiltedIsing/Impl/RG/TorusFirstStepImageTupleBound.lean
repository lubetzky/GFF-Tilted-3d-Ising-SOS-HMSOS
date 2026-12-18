-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarSide
public import TiltedIsing.Impl.RG.TorusFirstStepImageTupleTorusSide
public import TiltedIsing.Impl.RG.TorusFirstStepImagePrincipalSum
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # The per-tuple marked bound `htuple` from per-summand bounds

Part of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). For an injective row `q` and a regular source-free torus tuple
`⟨r, v ↦ Sum.inl (proj P_v)⟩` the difference `rowPhase · coefT − fibreSum` times `(r+1)!`
is the sum over label sets `S` and flat permutation indices `ι` of
`rowPhase · ΦT(S) · (sT(S, ι) − sP(S, ι, E))`: the torus BBF permutation entry minus the
exactly-closing principal sum `torusFirstStepPrincipalExact` at the line-lift equivalence
`E` of the summand (by the per-summand principal identity
`torusFirstStep_principalSum_eq`). Hence every per-summand marked bound
`rate · ‖sT − sP‖ ≤ B(S, ι)` gives
`rate · ‖rowPhase · coefT − fibreSum‖ ≤ (r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · B(S, ι)`
(`torusFirstStep_tupleDifference_le_of_termBound`).

The per-summand bound `hterm` (supplied by (e1),
`torusFirstStep_projectedSummand_jointImages`, with the weights of step (f)) and the
absolute summability `hsum` of the planar families (route step R6) are premises of this
conditional helper.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The consistency of an equivalence `E` of (input lifts, output lifts) with the joint
images of one BBF summand (the values produced by `torusFirstStep_bbfLineLiftEquiv_exists`;
the premise `hE` of `torusFirstStep_principalSum_eq`). -/
@[expose] def torusFirstStepLineLiftCompatible (T : RGTorusShape)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    (m : ℕ)
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T))) : Prop :=
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) P
  let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleBlackSlot role hbal i)
  let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleWhiteSlot role hbal j)
  let slot (j : Fin (firstTreeRoleCount role .external)) :=
    label (firstTreeRoleExternalSlot role hbal j)
  ∀ Z x,
    (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) ∧
    (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => rgPeriodLattice T.basis)
          0 x (σ j)
        else Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j) - Z (slot j).1.1))

/-- The exactly-closing principal sum of one BBF summand at the line-lift equivalence `E`:
`factor · Σ'_x fast(x.1) · ext(x.2) · planar((E.symm x).1)` (the left-hand side of
`torusFirstStep_principalSum_eq`, without `rowPhase · ΦT`). -/
@[expose] noncomputable def torusFirstStepPrincipalExact (T : RGTorusShape)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (a : GaussianOccurrenceFamily (Fin (r + 1))
      (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T))) : ℂ :=
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) P
  let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleBlackSlot role hbal i)
  let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleWhiteSlot role hbal j)
  let slot (j : Fin (firstTreeRoleCount role .external)) :=
    label (firstTreeRoleExternalSlot role hbal j)
  let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
  let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
    (Fin.cast (contractionHistoryBlack_length h).symm l))
  let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
    (Fin.cast (contractionHistoryWhite_length h).symm l))
  let fast (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T) :=
    ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
  let ext (β : Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T) :=
    ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let planar (Z : Fin (r + 1) → rgPeriodLattice T.basis) :=
    ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
      (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
        (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
  let vT := torusFirstStepImageRowGenerator T m q
  let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
    (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
  factor * ∑' x, fast x.1 * ext x.2 * planar (E.symm x).1

/-- **`htuple` from per-summand bounds (R5, R7).** See the module docstring. -/
theorem torusFirstStep_tupleDifference_le_of_termBound [LinearOrder FieldOccurrence]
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
    (rate : ℝ) (hrate : 0 ≤ rate)
    (B : ∀ S : Finset (Fin (r + 1)), TorusFirstStepBBFPermIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v =>
        (firstTreeCanonicalInputData L M (P v, decide (v ∈ S))).1))
      (fun j => (firstTreeInputSlotLabel (firstTreePatchWord fun v =>
        (firstTreeCanonicalInputData L M (P v, decide (v ∈ S))).1) j).2) (n + 2) → ℝ) :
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
    (∀ S (ι : TorusFirstStepBBFPermIndex (firstTreeInputWordFamily (words S))
        (fun j => (label S j).2) (n + 2)) E,
      torusFirstStepLineLiftCompatible T L M (p S) ι.1.val ι.1.property ι.2.1.val
        ι.2.2.1.val n ι.2.2.2 E →
      rate * ‖entryT S ι - torusFirstStepPrincipalExact T L M D y (p S) hi ι.1.val ι.1.property
        (firstTreeOccurrenceRelabel (firstTreeInputWordFamily (words S))
          (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label S j).2) ι.1.val)
            ι.1.property)) ι.2.1.val ι.2.2.1.val n q ι.2.2.2 E‖ ≤ B S ι) →
    rate * ‖rowPhase * torusFirstStepImageTupleCoefficient F β ξ hT D y
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
          (Finset.univ.image vT) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩‖ ≤
      ((r + 1).factorial : ℝ)⁻¹ * ∑ S, ∑ ι, ‖rowPhase * ΦT S‖ * B S ι := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase hsum hterm
  have hfac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hproj (v : Fin (r + 1)) : torusFirstStepPlanarPatternProjection T (P v) =
      some (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mpr ⟨hi v, rfl⟩
  -- the torus side (R4)
  have HT : torusFirstStepImageTupleCoefficient F β ξ hT D y
        ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
        (Finset.univ.image vT) * ((r + 1).factorial : ℂ) =
      ∑ S, ΦT S * ∑ ι, entryT S ι := by
    rw [torusFirstStep_tupleCoefficient_eq_sum_permSum_of_planarDet F T hT hβ hξ Q D y hy0 hy1
      hy2 L M P hchart hi hsmall hsmall18 vT hq hdety]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact congrArg (fun z => ΦT S * z) (torusFirstStepBBFCoordinatePermSum_eq_sum_entry (CT S)
      (firstTreeInputWordFamily (words S)) (fun j => (label S j).2) (idx S) (idx S)
      (eT S ∘ label S) vT)
  -- the planar side (R2, R3)
  have HP : torusFirstStepImageBulkFibreSum Q D L M sites T y n q
        ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩ *
        ((r + 1).factorial : ℂ) = ∑ S, ∑ ι, ∑' w, lam S w * entry S w ι :=
    torusFirstStepImageBulkFibreSum_eq_sum_permEntry Q D L M sites F T hT y n q r
      (fun v => torusFirstTrees_projectPlanarPattern T (P v) (hi v)) P hsmall18 hproj hdet1 genW
      hgenW hout himage hsum
  -- the per-summand principal identity (R5)
  have Hpr : ∀ S (ι : TorusFirstStepBBFPermIndex (firstTreeInputWordFamily (words S))
      (fun j => (label S j).2) (n + 2)), ∃ E,
      torusFirstStepLineLiftCompatible T L M (p S) ι.1.val ι.1.property ι.2.1.val
        ι.2.2.1.val n ι.2.2.2 E ∧
      ∑' w, lam S w * entry S w ι = rowPhase * ΦT S *
        torusFirstStepPrincipalExact T L M D y (p S) hi ι.1.val ι.1.property
          (firstTreeOccurrenceRelabel (firstTreeInputWordFamily (words S))
            (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label S j).2) ι.1.val)
              ι.1.property)) ι.2.1.val ι.2.2.1.val n q ι.2.2.2 E := by
    intro S ι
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
    refine ⟨E, hE, ?_⟩
    have H := torusFirstStep_principalSum_eq F T hT Q L M D hprofile y hy0 hy1 hy2 (p S) hi
      hsmall18 ι.1.val ι.1.property a ι.2.1.val ι.2.2.1.val n q hq sites dW genW hgenW hout
      ι.2.2.2 E hE
    refine Eq.trans (tsum_congr fun w => ?_) H.symm
    dsimp only
    rw [finset_univ_image_comp_equiv]
    rfl
  choose E hE hEq using Hpr
  -- the difference identity
  have key : (rowPhase * torusFirstStepImageTupleCoefficient F β ξ hT D y
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩
          (Finset.univ.image vT) -
        torusFirstStepImageBulkFibreSum Q D L M sites T y n q
          ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩) *
        ((r + 1).factorial : ℂ) =
      ∑ S, ∑ ι, rowPhase * ΦT S * (entryT S ι - torusFirstStepPrincipalExact T L M D y (p S) hi
        ι.1.val ι.1.property
        (firstTreeOccurrenceRelabel (firstTreeInputWordFamily (words S))
          (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label S j).2) ι.1.val)
            ι.1.property)) ι.2.1.val ι.2.2.1.val n q ι.2.2.2 (E S ι)) := by
    have hS (S : Finset (Fin (r + 1))) : rowPhase * (ΦT S * ∑ ι, entryT S ι) -
        ∑ ι, ∑' w, lam S w * entry S w ι =
        ∑ ι, rowPhase * ΦT S * (entryT S ι - torusFirstStepPrincipalExact T L M D y (p S) hi
          ι.1.val ι.1.property
          (firstTreeOccurrenceRelabel (firstTreeInputWordFamily (words S))
            (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label S j).2) ι.1.val)
              ι.1.property)) ι.2.1.val ι.2.2.1.val n q ι.2.2.2 (E S ι)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [hEq S ι]
      ring
    have hsplit : ∀ (c A Bf f : ℂ), (c * A - Bf) * f = c * (A * f) - Bf * f := fun _ _ _ _ => by
      ring
    refine (hsplit _ _ _ _).trans ?_
    refine (congrArg₂ (fun a b => rowPhase * a - b) HT HP).trans ?_
    refine (congrArg (· - _) (Finset.mul_sum _ _ _)).trans ?_
    refine (Finset.sum_sub_distrib _ _).symm.trans ?_
    exact Finset.sum_congr rfl fun S _ => hS S
  -- the bound
  have hXeq := (eq_inv_mul_iff_mul_eq₀ hfac).mpr ((mul_comm _ _).trans key)
  refine (congrArg (fun z : ℂ => rate * ‖z‖) hXeq).le.trans ?_
  have hnorm : ∀ b : ℂ, rate * ‖((r + 1).factorial : ℂ)⁻¹ * b‖ =
      ((r + 1).factorial : ℝ)⁻¹ * (rate * ‖b‖) := fun b => by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    ring
  refine (hnorm _).le.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun S _ => norm_sum_le _ _)) hrate).trans ?_
  have habs : ∀ (c d : ℂ) (Bv : ℝ), rate * ‖d‖ ≤ Bv → rate * ‖c * d‖ ≤ ‖c‖ * Bv :=
    fun c d Bv h => by
      rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  refine (Finset.mul_sum _ _ _).trans_le ?_
  refine Finset.sum_le_sum fun S _ => ?_
  refine (Finset.mul_sum _ _ _).trans_le ?_
  refine Finset.sum_le_sum fun ι _ => ?_
  exact habs _ _ _ (hterm S ι (E S ι) (hE S ι))

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepLineLiftCompatible`, `torusFirstStepPrincipalExact` — exposed packaging of
  the premise `hE` and of the left-hand side (without `rowPhase · ΦT`) of
  `torusFirstStep_principalSum_eq`.
* `torusFirstStep_tupleDifference_le_of_termBound` (R5 + R7; conditional helper) —
  data: torus `T ∈ F.tori`, certificate `Q` at `(β, ξ)`, `L, M`, cutoff `D` with the first
  profile, unit twists `y`, an injective row `q` (`hq`), planar lifts `P v` of a regular
  tuple (`hchart`, `hi`, projected size `< c_* n`, planar size `< n/(18C)`), the planar
  determinant hypotheses at twist `1` and at `y` (`hdet1`, `hdety`; both are instances of
  the planar slice's `∀ twist` clause), window labels `genW x` of every output lift,
  `rate ≥ 0` and bounds `B S ι`.
  Premises (beyond the data): `hsum` — absolute summability of every planar family
  `(Z, x) ↦ λ(S, Z, x) · Entry_P(S, Z, x, ι)` (route step R6); `hterm` — for every label
  set `S`, flat index `ι` and EVERY compatible line-lift equivalence `E`,
  `rate · ‖Entry_T(S, ι) − sP(S, ι, E)‖ ≤ B S ι` (supplied by (e1) with the weights of
  step (f)).
  Conclusion: `rate · ‖rowPhase · coefT(⟨r, inl ∘ proj P⟩, image vT) − fibreSum(q, ⟨r, inl ∘ proj P⟩)‖
  ≤ (r+1)!⁻¹ · Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · B S ι`.
  Proof: `(rowPhase·coefT − fibreSum)·(r+1)! = Σ_S Σ_ι rowPhase·ΦT(S)·(Entry_T − sP)` from
  R4 (`…_eq_sum_permSum_of_planarDet`), the planar side
  (`torusFirstStepImageBulkFibreSum_eq_sum_permEntry`) and the per-summand principal
  identity (`torusFirstStep_principalSum_eq` at the equivalence of
  `torusFirstStep_bbfLineLiftEquiv_exists`); then the triangle inequality. No constants.
-/
