-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotWeightedTerms
public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedMajorant

/-! # The tuple majorant with separate interior and exceptional costs

The comparison retains the common BBF image index and spatial
weights. The residual Gram product uses the actual column classes.
This feeds the pressure margin for each fat input in the rooted sum
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann MeasureTheory
open scoped BigOperators Classical ENNReal

/-- The per-index marked bound with lifted-line weights: `0` for an empty residual, otherwise
`‖factor‖ · (Σ'_x Wl x ‖line x‖) · Rres` with the weights of
`torusFirstStep_principalExact_liftedSlotBound` (`k + 1 = q − |S|`). -/
@[expose] noncomputable def torusFirstStepPermEntryBoundLiftedSlots (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ) (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (ι : TorusFirstStepBBFPermIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) (m + 2)) : ℝ :=
  if h0 : firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length = 0 then 0 else
  have hk : (firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1) + 1 =
      firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
  let k := firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1
  let P := ι.1.val
  let hbal := ι.1.property
  let S := ι.2.1.val
  let h := ι.2.2.1.val
  let σ := ι.2.2.2
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) P
  let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (firstTreePatchWord n))
    (firstTreeBalancedRoleEnum role hbal)
  let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleBlackSlot role hbal i)
  let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleWhiteSlot role hbal j)
  let slot (j : Fin (firstTreeRoleCount role .external)) :=
    label (firstTreeRoleExternalSlot role hbal j)
  let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
  let vT := torusFirstStepImageRowGenerator T m q
  let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
  let K v := rgTorusPatchMatrix (ST v)
    (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let C := torusFirstTreesSelectedCovariance K
    (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
  let e := torusFirstTreesTransformExternal K
    (torusFirstTreesPhysicalExternalVector ST D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
  let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
    (Fin.cast (contractionHistoryBlack_length h).symm l))
  let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
    (Fin.cast (contractionHistoryWhite_length h).symm l))
  let fast (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T) :=
    ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
  let ext (β : Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T) :=
    ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
  let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
    (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
  let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
  let Scn (j : Fin (k + 1)) :=
    let b := firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))
    torusFirstStepPatchColumnGramCost (firstTreeCanonicalInputData L M (p b.1)).2.2
      b.2 Cg u CgP uP
  let ρc (b' : Fin (Fintype.card (Σ v, Fin (n v)))) : ℝ :=
    ∑ l, ‖K (firstTreePatchEnum n b').1 l (firstTreePatchEnum n b').2‖ * Wn
  let ρ (_i j : Fin (k + 1)) : ℝ := ρc (colIx (contractionResidualWhite h (finCongr hk j)))
  let Rres := Rc ^ (k + 1) * (∏ j, Scn j) +
    ∑ i, ∑ j, (Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)) * ρ i j
  let Wl (x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T)) : ℝ :=
    (∏ w, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDiam L M p w))) *
      ∏ l, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDist L M p
        (firstTreePatchEnum n (rowL l)).1 (firstTreePatchEnum n (colL l)).1 (x.1 l).val))
  ‖factor‖ * ((∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
    (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
      Wl x * ‖fast x.1 * ext x.2‖) * Rres)

/-- **The per-index marked bound with lifted-line weights (`hterm`).** For every flat index
`ι` and every compatible line-lift equivalence `E`, `rate · ‖Entry_T(ι) − sP(ι, E)‖` is at most
`torusFirstStepPermEntryBoundLiftedSlots … ι`. -/
theorem torusFirstStep_permEntry_liftedSlotBound [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (rate : ℝ) (hrate : 0 ≤ rate)
    (aW c Wn : ℝ) (hc : 0 ≤ c) (hca : 2 * c ≤ aW)
    (hW : ∀ b w : HexCoord,
      Summable (fun γ : torusFirstStepModePeriodLattice T =>
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ : torusFirstStepModePeriodLattice T,
        firstIntegrationSpatialWeight aW (torusFirstStepModeCoordinates (w - b) + γ.val) *
          ‖torusFirstStepFastPairImage T D y b w γ‖ ≤ Wn)
    (hrateN : rate ≤ Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))))
    (ι : TorusFirstStepBBFPermIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin ι.2.1.val.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) ι.1.val)
            .external) → torusFirstStepModePeriodLattice T)))
    (hE : torusFirstStepLineLiftCompatible T L M p ι.1.val ι.1.property ι.2.1.val ι.2.2.1.val
      m ι.2.2.2 E) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let CT := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let eT := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
    let vT := torusFirstStepImageRowGenerator T m q
    rate * ‖torusFirstStepBBFPermEntry CT (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (eT ∘ label) vT ι -
      torusFirstStepPrincipalExact T L M D y p hi ι.1.val ι.1.property
        (firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
          (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
            ι.1.property)) ι.2.1.val ι.2.2.1.val m q ι.2.2.2 E‖ ≤
      torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi Cg u CgP uP c Wn m q ι := by
  intro n words label idx ST K CT eT vT
  let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label j).2) ι.1.val) ι.1.property)
  by_cases h0 : firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
      .fastBlack - ι.2.1.val.toList.length = 0
  · rw [torusFirstStepPermEntryBoundLiftedSlots, dif_pos h0]
    have H := torusFirstStep_principalExact_eq_of_emptyResidual F T hT L M D y hy0 hy1 hy2 p hi
      hsmall ι.1.val ι.1.property a ι.2.1.val ι.2.2.1.val h0 m q ι.2.2.2 E
    have H' : torusFirstStepBBFPermEntry CT (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (eT ∘ label) vT ι =
      torusFirstStepPrincipalExact T L M D y p hi ι.1.val ι.1.property a ι.2.1.val ι.2.2.1.val
        m q ι.2.2.2 E := H
    rw [H', sub_self, norm_zero, mul_zero]
  · rw [torusFirstStepPermEntryBoundLiftedSlots, dif_neg h0]
    have hk : (firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1) + 1 =
        firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
          .fastBlack - ι.2.1.val.toList.length := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    exact torusFirstStep_principalExact_liftedSlotBound F T hT L M D y hy0 hy1 hy2 p hi hsmall
      Cg u W B hrep CgP uP WP BP hrepP ι.1.val ι.1.property a ι.2.1.val ι.2.1.property
      ι.2.2.1.val hk m q ι.2.2.2 E rate hrate aW c Wn hc hca hW hrateN
      (fun i => firstTreePatchEnum_slotIndex_fst n _) (fun j => firstTreePatchEnum_slotIndex_fst n _)
      (Finset.mem_filter.mp ι.2.2.1.property).2 hE

/-- **`htuple`-shaped bound with lifted-line per-index bounds (premise `hsum`).** -/
theorem torusFirstStep_tupleDifference_le_liftedSlots [LinearOrder FieldOccurrence]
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
        torusFirstStepPermEntryBoundLiftedSlots T L M D y (p S) hi Cg u CgP uP c Wn n q ι := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase hsum
  exact torusFirstStep_tupleDifference_le_of_termBound F T hT hβ hξ Q L M D hprofile y hy0 hy1
    hy2 sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage rate hrate
    (fun S ι => torusFirstStepPermEntryBoundLiftedSlots T L M D y (p S) hi Cg u CgP uP c Wn n q ι) hsum
    (fun S ι E hE => torusFirstStep_permEntry_liftedSlotBound F T hT L M D y hy0 hy1 hy2 (p S) hi
      hsmall18 Cg u W B hrep CgP uP WP BP hrepP n q rate hrate aW c Wn hc hca hW hrateN ι E hE)

/-- **The per-tuple marked bound with lifted-line per-index bounds (no summability
premise).** -/
theorem torusFirstStep_tupleDifference_le_liftedSlotBound [LinearOrder FieldOccurrence]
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
        torusFirstStepPermEntryBoundLiftedSlots T L M D y (p S) hi Cg u CgP uP c Wn n q ι := by
  intro vT outs dW p nS Sz eW words label idx ΦP lam entry ST K CT eT ΦT entryT rowPhase
  exact torusFirstStep_tupleDifference_le_liftedSlots F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
    sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
    CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN
    (torusFirstStep_planarFamilies_summable F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
      sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
      CgP uP WP BP hrepP)

/-- The right-hand side of `torusFirstStep_tupleDifference_le_liftedSlotBound`:
`(r+1)!⁻¹ Σ_S Σ_ι ‖rowPhase · ΦT(S)‖ · torusFirstStepPermEntryBoundLiftedSlots(S, ι)`. -/
@[expose] noncomputable def torusFirstStepTupleMarkedMajorantLiftedSlots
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
    torusFirstStepPermEntryBoundLiftedSlots T L M D y (p S) hi Cg u CgP uP c Wn n q ι

/-- **The per-tuple marked bound, folded.** `torusFirstStep_tupleDifference_le_liftedSlotBound`
with its right-hand side written as `torusFirstStepTupleMarkedMajorantLiftedSlots`. -/
theorem torusFirstStep_tupleDifference_le_majorantLiftedSlots [LinearOrder FieldOccurrence]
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
      torusFirstStepTupleMarkedMajorantLiftedSlots Q T L M D y P hi Cg u CgP uP c Wn n q :=
  torusFirstStep_tupleDifference_le_liftedSlotBound F T hT hβ hξ Q L M D hprofile y hy0 hy1 hy2
    sites n q hq P hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage Cg u W B hrep
    CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN

/-- **The marked support function `g` of the comparison contract.** On a source-free
tuple all of whose patterns are below `c_* n` and below `n/(18C)`, the supremum over the
injective orderings `q` of `U` of the marked majorant at the chosen planar lifts; `0`
otherwise. -/
@[expose] noncomputable def torusFirstStepImageMarkedGLiftedSlots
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
      ENNReal.ofReal (torusFirstStepTupleMarkedMajorantLiftedSlots Q T L M D y
        (fun v => F.planarLift T hT (torusFirstStepSourceFreePattern (p.2 v)) (h v).1)
        (fun v => torusFirstTrees_canonicalLift_injective F T hT
          ⟨torusFirstStepSourceFreePattern (p.2 v), (h v).1⟩) Cg u CgP uP c Wn m q)
  else 0

/-- **`htuple` for the marked support function.** For every threshold
`aT ≤ min (c_*, (18 C)⁻¹)`, every injective row `q`, every source-free tuple `p` that is not
large at `aT`, and every rate `0 ≤ rate ≤ e^{c √(n/(6C))}` with `2c ≤ aW`:
`rate · ‖rowPhase · coefT(p) − fibreSum(p)‖ ≤ g p (image q)`. -/
theorem torusFirstStep_imageMarkedGLiftedSlots_htuple [LinearOrder FieldOccurrence]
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
        torusFirstStepImageMarkedGLiftedSlots F T hT Q L M D y Cg u CgP uP c Wn p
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
  have hbound := torusFirstStep_tupleDifference_le_majorantLiftedSlots F T hT hβ hξ Q L M D hprofile y
    hy0 hy1 hy2 sites n q hq Pl hchart hi hsmall hsmall18 hdet1 hdety genW hgenW hout himage
    Cg u W B hrep CgP uP WP BP hrepP rate hrate aW c Wn hc hca hW hrateN
  have heq : (⟨r, pp⟩ : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) =
      ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (Pl v) (hi v))⟩ := by
    refine congrArg (Sigma.mk r) (funext fun v => ?_)
    rw [hproj v]
    exact torusFirstStepSourceFreePattern_spec (pp v)
  have hge : ENNReal.ofReal (torusFirstStepTupleMarkedMajorantLiftedSlots Q T L M D y Pl hi
      Cg u CgP uP c Wn n q) ≤
      torusFirstStepImageMarkedGLiftedSlots F T hT Q L M D y Cg u CgP uP c Wn ⟨r, pp⟩
        (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) := by
    unfold torusFirstStepImageMarkedGLiftedSlots
    rw [dif_pos hcond]
    exact le_iSup_of_le n (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le rfl le_rfl)))
  refine le_trans ?_ hge
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hbound

end TiltedIsing.Impl.RG
