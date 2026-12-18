-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTupleBound
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedSummand
import Mathlib.Tactic

/-! # The per-summand marked bound (`hterm`) from step (e1)

Part of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: "On the short trees apply the marked Gram identity `eq:marked-gram-difference` to each contraction determinant … Thus the finite-size factor replaces one Gram pair without an inverse determinant"). For one BBF summand of a regular tuple
with a nonempty residual minor (`k + 1 = q − |S|`) and ANY compatible line-lift
equivalence `E`, step (e1) (`torusFirstStep_projectedSummand_jointImages`, at the lift
assignment `Z x = (E.symm x).1`) writes the torus summand and the exactly-closing principal
sum `torusFirstStepPrincipalExact` as the torus-closing and the exactly-closing sums of ONE
signed series. Its terms differ only on the marked minor images, whose closing is a
NONZERO period (`torusFirstStepMinorClosing`). Hence, with unit line weights and minor
weights `wgt ≥ 1` that are at least `rate` on every nonzero image (the weights of step (f)
for the residual minors), `torusFirstStep_markedDifference_le_of_weights` gives
`rate · ‖sT − sP‖ ≤ ‖factor‖ · (Σ'_x ‖line x‖) · Rres`
(`torusFirstStep_principalExact_markedBound`). The weighted image rows `hrow` (the
stretched-exponential decay of the nonzero images, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) are a premise.
When the residual is empty the two sums coincide
(`torusFirstStep_principalExact_eq_of_emptyResidual`).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The per-summand marked bound (nonempty residual).** See the module docstring. -/
theorem torusFirstStep_principalExact_markedBound [LinearOrder FieldOccurrence]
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
    (hw : ∀ x i j γ, 1 ≤ wgt x i j γ) (hwrate : ∀ x i j γ, γ ≠ 0 → rate ≤ wgt x i j γ) :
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
    rate * ‖torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j)) -
      torusFirstStepPrincipalExact T L M D y p hi P hbal a S h m q σ E‖ ≤
      ‖factor‖ * ((∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
          ‖fast x.1 * ext x.2‖) * Rres) := by
  intro n label idx role rowIx colIx slot o vT ST K C e rowL colL fast ext factor Rc Scn Rres hrow
  have ho (j : Fin (firstTreeRoleCount role .external)) :
      quotientHex (rgPeriodLattice T.basis) (o j) = torusFirstStepImageSiteEquiv T (vT (σ j)) :=
    torusFirstStepLegRep_quotient T m q (σ j)
  have hline := (torusFirstStep_projectedLines_hasSum F T hT L M D y hy0 hy1 hy2
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    p hi hsmall 0 rowL colL slot (fun j => vT (σ j)) o ho).2.2.2.2
  have H := torusFirstStep_projectedSummand_jointImages F T hT L M D y hy0 hy1 hy2
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    p hi hsmall Cg u W B hrep CgP uP WP BP hrepP a rowIx colIx slot (Finset.univ.image vT) S hS h
    hk (fun j => vT (σ j)) o ho (fun x => (E.symm x).1) (fun _ => 1) wgt ρ (fun _ => le_refl _)
    hw hrow
  obtain ⟨residual, hsT, hsP, hmass, hbound⟩ := H (by simpa only [one_mul] using hline)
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
  have hmass' : Summable (fun i : Σ _ : X, I => (fun _ => (1 : ℝ)) i.1 * wt i.1 i.2 *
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
      1 ≤ (fun _ => (1 : ℝ)) x *
        Sum.elim (fun _ => (1 : ℝ)) (fun m => wgt x m.1.1 m.1.2 m.2) m := by
    rintro x (_ | ⟨⟨i, j⟩, γ⟩)
    · simp
    · simpa only [one_mul, Sum.elim_inr] using hw x i j γ
  have hmark : ∀ (x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T))
      (m : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1)),
      ((torusFirstStepMinorClosing m : HexCoord) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
          = 0 → ¬ torusFirstStepMinorClosing m = 0 →
        rate ≤ (fun _ => (1 : ℝ)) x *
          Sum.elim (fun _ => (1 : ℝ)) (fun m => wgt x m.1.1 m.1.2 m.2) m := by
    rintro x (_ | ⟨⟨i, j⟩, γ⟩) _ hP
    · exact absurd rfl hP
    · have hγ : γ ≠ 0 := by
        intro h0
        apply hP
        change γ.val = 0
        rw [h0]
        rfl
      simpa only [one_mul, Sum.elim_inr] using hwrate x i j γ hγ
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
    (fun _ => (1 : ℝ)) wt rate _ _ hrate hsT'' hsP'' hPT hW1 hmass' hmark
  have hbound' : (∑' i : Σ _ : X, I, (fun _ => (1 : ℝ)) i.1 * wt i.1 i.2 * ‖value i‖) ≤
      ‖factor‖ * ((∑' x : X, (fun _ => (1 : ℝ)) x * ‖fast x.1 * ext x.2‖) * Rres) := hbound
  have hone : ‖factor‖ * ((∑' x : X, (fun _ => (1 : ℝ)) x * ‖fast x.1 * ext x.2‖) * Rres) =
      ‖factor‖ * ((∑' x : X, ‖fast x.1 * ext x.2‖) * Rres) := by
    simp only [one_mul]
  rw [hPE]
  exact hD.trans (hbound'.trans_eq hone)

/-- **The empty residual.** When `q − |S| = 0` the torus summand IS the exactly-closing
principal sum (`torusFirstStep_projectedSummand_jointImages_empty`). -/
theorem torusFirstStep_principalExact_eq_of_emptyResidual [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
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
    (hk0 : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack - S.toList.length = 0)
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
            .external) → torusFirstStepModePeriodLattice T))) :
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
    let vT := torusFirstStepImageRowGenerator T m q
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T))
    torusFirstStepBBFCoordinateSummand a (Matrix.of fun i j => C (rowIx i) (colIx j))
        (fun j => e (slot j)) (Finset.univ.image vT) S h (fun j => vT (σ j)) =
      torusFirstStepPrincipalExact T L M D y p hi P hbal a S h m q σ E := by
  intro n label idx role rowIx colIx slot vT ST K C e
  have ho (j : Fin (firstTreeRoleCount role .external)) :
      quotientHex (rgPeriodLattice T.basis) (torusFirstStepLegRep T m q (σ j)) =
        torusFirstStepImageSiteEquiv T (vT (σ j)) :=
    torusFirstStepLegRep_quotient T m q (σ j)
  obtain ⟨-, -, hsum⟩ := torusFirstStep_projectedSummand_jointImages_empty F T hT L M D y hy0
    hy1 hy2 (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
    (torusFirstStepImageSiteEquiv T) p hi hsmall a rowIx colIx slot (Finset.univ.image vT) S h
    hk0 (fun j => vT (σ j)) (fun j => torusFirstStepLegRep T m q (σ j)) ho
    (fun x => (E.symm x).1)
  unfold torusFirstStepPrincipalExact
  dsimp only
  rw [finset_univ_image_comp_equiv, ← tsum_mul_left]
  exact hsum.tsum_eq.symm

end TiltedIsing.Impl.RG

/-! ## Statement (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not a source node)

* `torusFirstStep_principalExact_markedBound` — data: one BBF summand of a regular tuple
  (`hi`, size `< n/(18C)`), the torus and planar Gram representations (`hrep`, `hrepP`), a
  nonempty residual (`hk : k + 1 = q − |S|`), a row `q`, a bijection `σ` of the external
  slots with the legs, ANY equivalence `E` of lifts with joint images, `rate ≥ 0`, minor
  weights `wgt ≥ 1` with `wgt ≥ rate` on every nonzero image (`hwrate`; this IS the weight
  inequality of step (f) for the residual minors: the marked terms are exactly the nonzero
  minor images), and bounds `ρ`.
  Premise: `hrow` — the weighted image rows of the residual entries at the lift `(E.symm x).1`
  are summable with sums `≤ ρ i j` (the stretched-exponential decay of the nonzero images;
  NOT discharged here).
  Conclusion: `rate · ‖sT − torusFirstStepPrincipalExact(… E)‖ ≤ ‖factor‖ · (Σ'_x ‖line x‖) · Rres`,
  `Rres = Rc^{k+1} Sc^{k+1} + Σ_{ij} Rc^k Sc^k ρ_{ij}`, `Rc, Sc` from the Gram constants.
  Proof: (e1) with unit line weights and `Z x = (E.symm x).1`, then
  `torusFirstStep_markedDifference_le_of_weights`.
* `torusFirstStep_principalExact_eq_of_emptyResidual` — same data without Gram
  representations and weights, `q − |S| = 0`: `sT = torusFirstStepPrincipalExact(… E)`
  (exact; `planar ≡ 1`).
-/
