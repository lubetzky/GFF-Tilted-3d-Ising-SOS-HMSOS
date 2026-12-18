-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarMismatch
import Mathlib.Tactic

/-! # The exactly-closing images of one BBF summand, summed over all lifts (item (e3))

Step (e1) (`torusFirstStep_projectedSummand_jointImages`) writes one torus BBF summand of
a projected canonical tuple as a series over joint images (tree-line images, external-line
images, minor images); its exactly-closing part is `factor · Σ'_x line x · planar (Z x)`,
with `Z x` any lift of the inputs attached to the joint image `x`. Here `Z x` is the input
part of the inverse of the line-lift equivalence `E` of
`torusFirstStep_bbfLineLiftEquiv_exists`, the sum is reindexed by `E` over the pairs
(input lifts, output lift), and every term is identified with the planar BBF summand of the
lifted patches times the boundary character of the output lift, the two ordering signs of
the lifted outputs and the planar input prefactor (`torusFirstStep_principalTerm_eq`; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the lifts of a principal image are consistent in one planar neighbourhood,
and the periodized propagator is the sum of its planar images "multiplied by unit phases").
A bijection `σ` of the external slots with the legs that attaches some slot to a leg of
its own colour contributes zero on both sides
(`torusFirstStep_externalImages_prod_eq_zero_of_colour`,
`torusFirstStep_planarSummand_eq_zero_of_colour_row`), so the identity needs no colour
hypothesis.

The window of an output lift `x` (its size `dW x` and the labels `genW x` of the lifted
colour-reversed outputs, `hk`) is a parameter; `firstTreeWindowLabels_exist` supplies it.
The identity is between `tsum`s and needs no summability: the reindexing is by an
equivalence and the terms agree pointwise.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The exactly-closing images of one BBF summand over all lifts.** See the module
docstring. -/
theorem torusFirstStep_principalSum_eq [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β₀ : ℝ} {hβ : β₀ ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β₀ hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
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
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : (Fin (m + 1) → rgPeriodLattice T.basis) → ℕ)
    (genW : ∀ x, Fin (m + 2) → Fin (2 * dW x))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hk : ∀ x i, firstTreeWindowOutput sites (dW x) (genW x i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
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
    (∀ Z x,
      (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
        (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
              (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
          Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
              (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) ∧
      (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
        (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => rgPeriodLattice T.basis)
            0 x (σ j)
          else Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j) - Z (slot j).1.1))) →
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
    let Sz (Z : Fin (r + 1) → rgPeriodLattice T.basis) v := (Sc v).translate (Z v).val
    let CW (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
        Matrix (Fin (firstTreeRoleCount role .fastBlack))
          (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance (Sz Z) D.cutoff (rowIx i) (colIx j)
    let eW (Z : Fin (r + 1) → rgPeriodLattice T.basis) (d : ℕ) :=
      firstTreePatchConvolutionVector (Sz Z) D.cutoff D.profile.toFun D.cutoff.d.val 1
        (firstTreeWindowSite sites d)
    let vT := torusFirstStepImageRowGenerator T m q
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 *
          firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    torusFirstStepImageTorusRowPhase T y m q * ΦT *
        (factor * ∑' x, fast x.1 * ext x.2 * planar (E.symm x).1) =
      ∑' w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis),
        (((∏ j, torusFirstStepImageTwist T y m q.1 j (w.2 j)) *
          (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
            initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) *
            ΦP) *
          torusFirstStepBBFCoordinateSummand a (CW w.1) (fun j => eW w.1 (dW w.2) (slot j))
            (Finset.univ.image (genW w.2 ∘ σ)) S h (fun j => genW w.2 (σ j)) := by
  intro n Sc label idx role rowIx colIx slot o hE rowL colL fast ext cube planar Sz CW eW vT K ΦT
    ΦP factor
  have hre : ∑' x, fast x.1 * ext x.2 * planar (E.symm x).1 =
      ∑' w, fast (E w).1 * ext (E w).2 * planar w.1 := by
    rw [← E.tsum_eq]
    simp only [Equiv.symm_apply_apply]
  rw [hre, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  obtain ⟨Z, x⟩ := w
  obtain ⟨hγ, hβ⟩ := hE Z x
  by_cases hcol : ∀ j, (slot j).2 = !q.1 (σ j)
  · have H := torusFirstStep_principalTerm_eq F T hT Q L M D hprofile y hy0 hy1 hy2 p hi hsmall
      P hbal a S h m q hq x sites (dW x) (genW x) (hgenW x) (hk x) σ Z (E (Z, x)).1
      (E (Z, x)).2 hγ hβ hcol
    dsimp only at H
    dsimp only
    rw [H]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hcol
    have hj₀' : (slot j₀).2 = q.1 (σ j₀) := by
      revert hj₀
      cases (slot j₀).2 <;> cases q.1 (σ j₀) <;> simp
    have hext : ext (E (Z, x)).2 = 0 :=
      torusFirstStep_externalImages_prod_eq_zero_of_colour T L M D y _ _ p hi 0 slot o
        (E (Z, x)).2 j₀ hj₀'
    have hW : torusFirstStepBBFCoordinateSummand a (CW Z) (fun j => eW Z (dW x) (slot j))
        (Finset.univ.image (genW x ∘ σ)) S h (fun j => genW x (σ j)) = 0 :=
      torusFirstStep_planarSummand_eq_zero_of_colour_row F T hT L M D hprofile y hy0
        hy1 hy2 p hi hsmall a rowIx colIx slot S h m q x sites (dW x) (genW x) (hgenW x) (hk x) σ
        Z ⟨j₀, hj₀'⟩
    dsimp only
    rw [hW, hext]
    simp only [mul_zero, zero_mul]

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStep_principalSum_eq` — item (e3), the principal part of one BBF summand.
  Data: a canonical tuple `p` of embedded patterns below `n/(18C)` (`hi`, `hsmall`), one
  BBF summand (`P`, `hbal`, `a`, `S`, `h`), a row `q` with distinct generators (`hq`), a
  bijection `σ` of the external slots with the legs, an equivalence `E` of (input lifts,
  output lifts) with the joint images whose values are the consistency conditions of
  `torusFirstStep_bbfLineLiftEquiv_exists` (premise `hE`), and per output lift `x` a window
  (`dW x`, injective labels `genW x` of the lifted colour-reversed outputs, `hk`).
  Lean: `rowPhase(q) · ΦT · (factor · Σ'_x fast x.1 · ext x.2 · planar((E.symm x).1)) =
  Σ'_{(Z, x)} (∏ twist(x) · oS(wO ∘ genW x) · oS(wT(image genW x)) · ΦP) ·
  summandW(Z, genW x ∘ σ)`, the planar summand of the patches translated by `Z` in the
  window of `x`. No summability premise; no colour premise (both sides vanish termwise at
  a colour mismatch). Premises otherwise those of `torusFirstStep_principalTerm_eq`.
  No constants.
-/
