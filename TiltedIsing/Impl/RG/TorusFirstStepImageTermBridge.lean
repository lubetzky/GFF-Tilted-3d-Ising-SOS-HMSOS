-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTermBoundExplicit
import Mathlib.Tactic

/-! # The per-index bound in the vocabulary of `torusFirstStep_tupleDifference_le_of_termBound`

For every flat permutation index `ι` of the BBF expansion of a tuple `p` (choice `P`,
tree `S`, history `h`, external bijection `σ`) and every line-lift equivalence `E`
compatible with `ι`, the torus permutation entry and the exactly-closing principal sum
differ, after multiplication by `rate`, by at most `torusFirstStepPermEntryBound`: `0` when
the residual is empty (`torusFirstStep_principalExact_eq_of_emptyResidual`), and otherwise
`‖factor‖ · (Σ'_x Wl x ‖line x‖) · Rres` with the explicit weights of
`torusFirstStep_principalExact_explicitBound`. The bound does not depend on `E`. This is
the premise `hterm` of `torusFirstStep_tupleDifference_le_of_termBound` for every label
set (`torusFirstStep_permEntry_explicitBound`).

These are proof-structure lemmas, not source statements (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The per-index marked bound: `0` for an empty residual, otherwise
`‖factor‖ · (Σ'_x Wl x ‖line x‖) · Rres` with the explicit weights of
`torusFirstStep_principalExact_explicitBound` (`k + 1 = q − |S|`). -/
@[expose] noncomputable def torusFirstStepPermEntryBound (T : RGTorusShape) (L : ℕ+)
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
  let Scn := max (max 1 (Cg / u)) (max 1 (CgP / uP))
  let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
  let ρc (a' b' : Fin (Fintype.card (Σ v, Fin (n v)))) : ℝ :=
    ∑ l, ‖K (firstTreePatchEnum n b').1 l (firstTreePatchEnum n b').2‖ *
      (firstIntegrationSpatialWeight c (torusFirstStepModeCoordinates
        ((Sc (firstTreePatchEnum n a').1).white (firstTreePatchEnum n a').2 -
          (Sc (firstTreePatchEnum n b').1).black l)) * Wn)
  let ρ (i j : Fin (k + 1)) : ℝ := ρc (rowIx (contractionResidualBlack h (finCongr hk i)))
    (colIx (contractionResidualWhite h (finCongr hk j)))
  let Rres := Rc ^ (k + 1) * Scn ^ (k + 1) + ∑ i, ∑ j, Rc ^ k * Scn ^ k * ρ i j
  let Wl (x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T)) : ℝ :=
    ∏ l, firstIntegrationSpatialWeight (2 * c) (x.1 l).val
  ‖factor‖ * ((∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
    (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
      Wl x * ‖fast x.1 * ext x.2‖) * Rres)

/-- **The per-index marked bound (`hterm`).** For every flat index `ι` and every
compatible line-lift equivalence `E`, `rate · ‖Entry_T(ι) − sP(ι, E)‖` is at most
`torusFirstStepPermEntryBound … ι`. -/
theorem torusFirstStep_permEntry_explicitBound [LinearOrder FieldOccurrence]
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
      torusFirstStepPermEntryBound T L M D y p hi Cg u CgP uP c Wn m q ι := by
  intro n words label idx ST K CT eT vT
  let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum (firstTreeChoiceRole (fun j => (label j).2) ι.1.val) ι.1.property)
  by_cases h0 : firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
      .fastBlack - ι.2.1.val.toList.length = 0
  · rw [torusFirstStepPermEntryBound, dif_pos h0]
    have H := torusFirstStep_principalExact_eq_of_emptyResidual F T hT L M D y hy0 hy1 hy2 p hi
      hsmall ι.1.val ι.1.property a ι.2.1.val ι.2.2.1.val h0 m q ι.2.2.2 E
    have H' : torusFirstStepBBFPermEntry CT (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (eT ∘ label) vT ι =
      torusFirstStepPrincipalExact T L M D y p hi ι.1.val ι.1.property a ι.2.1.val ι.2.2.1.val
        m q ι.2.2.2 E := H
    rw [H', sub_self, norm_zero, mul_zero]
  · rw [torusFirstStepPermEntryBound, dif_neg h0]
    have hk : (firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1) + 1 =
        firstTreeRoleCount (firstTreeChoiceRole (fun j => (label j).2) ι.1.val)
          .fastBlack - ι.2.1.val.toList.length := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    exact torusFirstStep_principalExact_explicitBound F T hT L M D y hy0 hy1 hy2 p hi hsmall
      Cg u W B hrep CgP uP WP BP hrepP ι.1.val ι.1.property a ι.2.1.val ι.2.1.property
      ι.2.2.1.val hk m q ι.2.2.2 E rate hrate aW c Wn hc hca hW hrateN
      (fun i => firstTreePatchEnum_slotIndex_fst n _) (fun j => firstTreePatchEnum_slotIndex_fst n _)
      (Finset.mem_filter.mp ι.2.2.1.property).2 hE

end TiltedIsing.Impl.RG


/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepPermEntryBound` — `0` if the residual of the flat index `ι` is empty,
  otherwise `‖factor‖ · ((Σ'_x Wl x ‖fast x.1 ext x.2‖) · Rres)` with the explicit weights of
  `torusFirstStep_principalExact_explicitBound` and `k = q − |S| − 1`.
* `torusFirstStep_permEntry_explicitBound` — for a tuple `p` of embedded patterns below
  `n/(18C)`, Gram representations, analytic data `c, aW, Wn, hW, rate ≤ e^{c√(n/(6C))}`, a
  flat index `ι` and a compatible `E`:
  `rate · ‖Entry_T(ι) − sP(ι, E)‖ ≤ torusFirstStepPermEntryBound … ι`. This is exactly the
  premise `hterm` of `torusFirstStep_tupleDifference_le_of_termBound` at `p = p S`.
  Proof: empty residual — `torusFirstStep_principalExact_eq_of_emptyResidual`; otherwise
  `torusFirstStep_principalExact_explicitBound` with `hrowA, hcolA` from
  `firstTreePatchEnum_slotIndex_fst` and the history compatibility from the filter
  membership of `ι`.
-/
