-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTermBoundWeighted
import Mathlib.Tactic

/-! # The per-summand marked bound with explicit weights

Step (f) of the finite-size comparison of `lem:finite-size-source-kernels` for one BBF
summand with a nonempty residual (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), with every premise of
`torusFirstStep_principalExact_markedBound_lineWeights` discharged:
* line weights `Wl x = Π_l e^{2c√|γ_l|}` on the tree-line images `γ_l = x.1 l`;
* residual weights `wgt x i j γ = e^{c√|R(Z_u − Z_v) + γ|}` at the lifts `Z = (E.symm x).1`
  (the length of the residual image relative to the lifts);
* the marked condition `rate ≤ Wl · wgt` on every nonzero image, from the cycle
  inequality `torusFirstStep_markedWeight_le` (the line images are the lift differences
  by the compatibility of `E`, the lines are the tree edges by the compatibility of `h`);
* the residual rows `hrow`, uniform in the lifts, from
  `torusFirstStep_projectedFastImage_liftWeightedRow` (bound `ρ`);
* the summability of the weighted lines, from the same rows at the zero lift with
  exponent `2c` and the external image rows.
The analytic inputs are a weighted pair-row bound `hW` at an exponent `aW ≥ 2c` (the
conclusion of `torusFirstStep_fastPairImage_weightedRow`) and `rate ≤ e^{c√(n/(6C))}`.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The per-summand marked bound with explicit weights (nonempty residual).** See the
module docstring. -/
theorem torusFirstStep_principalExact_explicitBound [LinearOrder FieldOccurrence]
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
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    {k : ℕ} (hk : k + 1 = firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack - S.toList.length)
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
            .external) → torusFirstStepModePeriodLattice T)))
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
    (∀ i, (firstTreePatchEnum n (rowIx i)).1 = a.blackVertex i) →
    (∀ j, (firstTreePatchEnum n (colIx j)).1 = a.whiteVertex j) →
    ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h →
    torusFirstStepLineLiftCompatible T L M p P hbal S h m σ E →
    rate * ‖torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j)) -
      torusFirstStepPrincipalExact T L M D y p hi P hbal a S h m q σ E‖ ≤
      ‖factor‖ * ((∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
          Wl x * ‖fast x.1 * ext x.2‖) * Rres)  := by
  intro n label idx role rowIx colIx slot o vT ST K C e rowL colL fast ext factor Rc Scn Sc ρc ρ
    Rres Wl hrowA hcolA hcomp hE
  let X := (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
    (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T)
  have ho (j : Fin (firstTreeRoleCount role .external)) :
      quotientHex (rgPeriodLattice T.basis) (o j) = torusFirstStepImageSiteEquiv T (vT (σ j)) :=
    torusFirstStepLegRep_quotient T m q (σ j)
  -- the tree lines are the tree edges
  let src (l : Fin S.toList.length) := (firstTreePatchEnum n (rowL l)).1
  let dst (l : Fin S.toList.length) := (firstTreePatchEnum n (colL l)).1
  have hends (l : Fin S.toList.length) :
      s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2) := by
    have H := contractionHistoryCompatible_get S.toList a.blackVertex a.whiteVertex h hcomp l
    simpa only [src, dst, rowL, colL, hrowA, hcolA] using H
  -- the tree-line images are the lift differences
  have hZ (x : X) (l : Fin S.toList.length) : x.1 l = torusFirstStep_periodModeEquiv T
      ((E.symm x).1 (src l) - (E.symm x).1 (dst l)) := by
    have H : (E ((E.symm x).1, (E.symm x).2)).1 l = torusFirstStep_periodModeEquiv T
        ((E.symm x).1 (firstTreePatchEnum n (rowL l)).1 -
          (E.symm x).1 (firstTreePatchEnum n (colL l)).1) := (hE (E.symm x).1 (E.symm x).2).1 l
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at H
    exact H
  let wgt (x : X) (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) : ℝ :=
    firstIntegrationSpatialWeight c (torusFirstStepModeCoordinates
      (((E.symm x).1 (firstTreePatchEnum n (rowIx (contractionResidualBlack h (finCongr hk i)))).1).val -
        ((E.symm x).1 (firstTreePatchEnum n
          (colIx (contractionResidualWhite h (finCongr hk j)))).1).val) + γ.val)
  have hc2 : 0 ≤ 2 * c := by positivity
  have hWl (x : X) : 1 ≤ Wl x := by
    calc (1 : ℝ) = ∏ _l : Fin S.toList.length, (1 : ℝ) := by simp
      _ ≤ Wl x := by
          change ∏ _l : Fin S.toList.length, (1 : ℝ) ≤
            ∏ l, firstIntegrationSpatialWeight (2 * c) (x.1 l).val
          gcongr with l
          exact one_le_firstIntegrationSpatialWeight hc2 _
  have hw (x : X) (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :
      1 ≤ wgt x i j γ := one_le_firstIntegrationSpatialWeight hc _
  have hwrate (x : X) (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T)
      (hγ : γ ≠ 0) : rate ≤ Wl x * wgt x i j γ := by
    have H := torusFirstStep_markedWeight_le F hT S hS src dst hends c rate hc hrateN
      (E.symm x).1 (firstTreePatchEnum n (rowIx (contractionResidualBlack h (finCongr hk i)))).1
      (firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))).1 γ hγ
    have hprod : Wl x = ∏ l, firstIntegrationSpatialWeight (2 * c)
        (torusFirstStep_periodModeEquiv T ((E.symm x).1 (src l) - (E.symm x).1 (dst l))).val :=
      Finset.prod_congr rfl fun l _ => by rw [hZ x l]
    rw [hprod]
    exact H
  have hca' : c ≤ aW := by linarith
  have hrow (x : X) (i j : Fin (k + 1)) :
      Summable (fun γ => wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi
        (E.symm x).1 (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (E.symm x).1
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j :=
    torusFirstStep_projectedFastImage_liftWeightedRow T L M D y p hi aW c Wn hc hca' hW
      (E.symm x).1 _ _
  -- the weighted lines are summable
  have hF (l : Fin S.toList.length) : Summable (fun γ : torusFirstStepModePeriodLattice T =>
      firstIntegrationSpatialWeight (2 * c) γ.val *
        ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖) := by
    have H := (torusFirstStep_projectedFastImage_liftWeightedRow T L M D y p hi aW (2 * c) Wn hc2
      hca hW 0 (rowL l) (colL l)).1
    simpa only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_self, map_zero, zero_add] using H
  have hfastW := (jetKernelOneStep_fintype_product_rows
    (fun l γ => firstIntegrationSpatialWeight (2 * c) γ.val *
      ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)
    (fun l => ∑' γ, firstIntegrationSpatialWeight (2 * c) γ.val *
      ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)
    (fun _ _ => mul_nonneg (firstIntegrationSpatialWeight_pos _ _).le (norm_nonneg _))
    hF (fun _ => le_rfl)).1
  have hext : Summable (fun β => ‖ext β‖) :=
    (torusFirstStep_projectedLines_hasSum F T hT L M D y hy0 hy1 hy2
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
      p hi hsmall 0 rowL colL slot (fun j => vT (σ j)) o ho).2.2.1
  have hlineW : Summable (fun x : X => Wl x * ‖fast x.1 * ext x.2‖) := by
    refine (Summable.mul_of_nonneg hfastW hext
      (fun _ => Finset.prod_nonneg fun _ _ =>
        mul_nonneg (firstIntegrationSpatialWeight_pos _ _).le (norm_nonneg _))
      (fun _ => norm_nonneg _)).congr fun x => ?_
    simp only [Wl, fast, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ring
  exact torusFirstStep_principalExact_markedBound_lineWeights F T hT L M D y hy0 hy1 hy2 p hi
    hsmall Cg u W B hrep CgP uP WP BP hrepP P hbal a S hS h hk m q σ E rate hrate wgt ρ Wl hWl hw
    hwrate hrow hlineW

end TiltedIsing.Impl.RG

/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_principalExact_explicitBound` — data: as
  `torusFirstStep_principalExact_markedBound_lineWeights` without `Wl, wgt, ρ`; analytic
  data `0 ≤ c`, `2c ≤ aW`, a weighted pair-row bound `hW` at exponent `aW` with bound `Wn`
  (the conclusion of `torusFirstStep_fastPairImage_weightedRow`), `0 ≤ rate ≤ e^{c√(n/(6C))}`.
  Premises (arrows): the residual slot maps are the black/white vertices of `a`
  (`hrowA`, `hcolA`), `h` is compatible with the tree `S`, and `E` is compatible
  (`torusFirstStepLineLiftCompatible`).
  Conclusion: `rate · ‖sT − sP(E)‖ ≤ ‖factor‖ · ((Σ'_x Wl x ‖fast x.1 ext x.2‖) · Rres)` with
  `Wl x = Π_l e^{2c√|x.1 l|}` and `ρ i j = Σ_l ‖K_{j} l‖ e^{c√|R(w_i − b_l)|} Wn` (independent
  of `E`, of the lifts and of `n`).
  Quantifier order: all data before the conclusion; `c, aW, Wn` are free (to be fixed by the
  consumer). Constant dependence: `ρ` depends on the patch data and on `c, Wn` only.
-/
