-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTermBound
public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # The per-summand marked bound with line weights

As `torusFirstStep_principalExact_markedBound` (step (e1) at the lift assignment
`Z x = (E.symm x).1`), with general line weights `Wl ≥ 1`: the marked terms (nonzero
closing) need only `rate ≤ Wl x · wgt x i j γ`. This is the form required by the source's
argument (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): a nonprincipal residual image is paid either by its own
length or by the length of the lifted tree, i.e. by the product of the two weights
(`torusFirstStep_markedWeight_le`); with unit line weights the residual image rows could
not be bounded uniformly in the lifts.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The per-summand marked bound with line weights (nonempty residual).** -/
theorem torusFirstStep_principalExact_markedBound_lineWeights [LinearOrder FieldOccurrence]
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
    (wgt : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T) →
        Fin (k + 1) → Fin (k + 1) → torusFirstStepModePeriodLattice T → ℝ)
    (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (Wl : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T) → ℝ) (hWl : ∀ x, 1 ≤ Wl x)
    (hw : ∀ x i j γ, 1 ≤ wgt x i j γ)
    (hwrate : ∀ x i j γ, γ ≠ 0 → rate ≤ Wl x * wgt x i j γ) :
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
    let Rres := Rc ^ (k + 1) * Scn ^ (k + 1) + ∑ i, ∑ j, Rc ^ k * Scn ^ k * ρ i j
    (∀ x i j,
      Summable (fun γ => wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi
        (E.symm x).1 (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (E.symm x).1
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j) →
    Summable (fun x => Wl x * ‖fast x.1 * ext x.2‖) →
    rate * ‖torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j)) -
      torusFirstStepPrincipalExact T L M D y p hi P hbal a S h m q σ E‖ ≤
      ‖factor‖ * ((∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
          Wl x * ‖fast x.1 * ext x.2‖) * Rres) := by
  intro n label idx role rowIx colIx slot o vT ST K C e rowL colL fast ext factor Rc Scn Rres hrow
    hlineW
  have ho (j : Fin (firstTreeRoleCount role .external)) :
      quotientHex (rgPeriodLattice T.basis) (o j) = torusFirstStepImageSiteEquiv T (vT (σ j)) :=
    torusFirstStepLegRep_quotient T m q (σ j)
  have H := torusFirstStep_projectedSummand_jointImages F T hT L M D y hy0 hy1 hy2
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    p hi hsmall Cg u W B hrep CgP uP WP BP hrepP a rowIx colIx slot (Finset.univ.image vT) S hS h
    hk (fun j => vT (σ j)) o ho (fun x => (E.symm x).1) Wl wgt ρ hWl
    hw hrow
  obtain ⟨residual, hsT, hsP, hmass, hbound⟩ := H hlineW
  have hPE : torusFirstStepPrincipalExact T L M D y p hi P hbal a S h m q σ E =
      factor * ∑' x, fast x.1 * ext x.2 * ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex
          (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
            (fun v => ((E.symm x).1 v).val) (rowIx i) (colIx j)) s h).det := by
    unfold torusFirstStepPrincipalExact
    dsimp only
    rw [finset_univ_image_comp_equiv]
  let X := (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
    (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T)
  let I := TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1)
  let value : (Σ _ : X, I) → ℂ := fun i => factor * (fast i.1.1 * ext i.1.2 * residual i.1 i.2)
  let closedT : I → Prop := fun m =>
    ((torusFirstStepMinorClosing m : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T) = 0
  let closedP : I → Prop := fun m => torusFirstStepMinorClosing m = 0
  let wt : X → I → ℝ := fun x => Sum.elim (fun _ => (1 : ℝ)) (fun m => wgt x m.1.1 m.1.2 m.2)
  have hsT' : HasSum (fun i => if closedT i.2 then value i else 0)
      (torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j))) := hsT
  have hsP' : HasSum (fun i => if closedP i.2 then value i else 0) (factor * ∑' x, fast x.1 *
      ext x.2 * ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex
          (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
            (fun v => ((E.symm x).1 v).val) (rowIx i) (colIx j)) s h).det) := hsP
  have hmass' : Summable (fun i : Σ _ : X, I => Wl i.1 * wt i.1 i.2 *
      ‖value i‖) := hmass
  have hPT : ∀ m : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1),
      torusFirstStepMinorClosing m = 0 →
        ((torusFirstStepMinorClosing m : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
          = 0 := by
    intro m hm
    rw [hm]
    rfl
  have hW1 : ∀ (x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T))
      (m : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1)),
      1 ≤ Wl x *
        Sum.elim (fun _ => (1 : ℝ)) (fun m => wgt x m.1.1 m.1.2 m.2) m := by
    rintro x (_ | ⟨⟨i, j⟩, γ⟩)
    · simpa only [Sum.elim_inl, mul_one] using hWl x
    · simp only [Sum.elim_inr]
      nlinarith [hWl x, hw x i j γ]
  have hmark : ∀ (x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T))
      (m : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1)),
      ((torusFirstStepMinorClosing m : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
          = 0 → ¬ torusFirstStepMinorClosing m = 0 →
        rate ≤ Wl x *
          Sum.elim (fun _ => (1 : ℝ)) (fun m => wgt x m.1.1 m.1.2 m.2) m := by
    rintro x (_ | ⟨⟨i, j⟩, γ⟩) _ hP
    · exact absurd rfl hP
    · have hγ : γ ≠ 0 := by
        intro h0
        apply hP
        change γ.val = 0
        rw [h0]
        rfl
      simpa only [Sum.elim_inr] using hwrate x i j γ hγ
  have hsT'' : HasSum (fun i : Σ _ : X, I =>
      @ite ℂ (closedT i.2) (Classical.propDecidable (closedT i.2)) (value i) 0)
      (torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j))) := by
    convert hsT' using 3
  have hsP'' : HasSum (fun i : Σ _ : X, I =>
      @ite ℂ (closedP i.2) (Classical.propDecidable (closedP i.2)) (value i) 0)
      (factor * ∑' x, fast x.1 * ext x.2 * ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex
          (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
            (fun v => ((E.symm x).1 v).val) (rowIx i) (colIx j)) s h).det) := by
    convert hsP' using 3
  have hD := torusFirstStep_markedDifference_le_of_weights value closedT closedP
    Wl wt rate _ _ hrate hsT'' hsP'' hPT hW1 hmass' hmark
  have hbound' : (∑' i : Σ _ : X, I, Wl i.1 * wt i.1 i.2 * ‖value i‖) ≤
      ‖factor‖ * ((∑' x : X, Wl x * ‖fast x.1 * ext x.2‖) * Rres) := hbound
  rw [hPE]
  exact hD.trans hbound'

end TiltedIsing.Impl.RG

/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_principalExact_markedBound_lineWeights` — the data of
  `torusFirstStep_principalExact_markedBound` (one BBF summand with nonempty residual
  `k + 1 = q − |S|`, Gram representations `hrep`, `hrepP`, an arbitrary equivalence `E`)
  plus line weights `Wl ≥ 1`, residual weights `wgt ≥ 1` with
  `γ ≠ 0 → rate ≤ Wl x · wgt x i j γ` (`hwrate`).
  Premises (arrows): `hrow` (weighted residual rows at the lifts `(E.symm x).1`, bounded by
  `ρ i j`) and the summability of `x ↦ Wl x · ‖fast x.1 · ext x.2‖`.
  Conclusion: `rate · ‖sT − sP(E)‖ ≤ ‖factor‖ · ((Σ'_x Wl x ‖fast x.1 ext x.2‖) · Rres)`,
  `Rres = Rc^{k+1} Scn^{k+1} + Σ_{i,j} Rc^k Scn^k ρ i j`.
  Proof: step (e1) with line weights `Wl` (`torusFirstStep_projectedSummand_jointImages`)
  and `torusFirstStep_markedDifference_le_of_weights`. No new constants.
-/
