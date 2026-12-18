-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
public import TiltedIsing.Impl.RG.TorusFirstStepImageTermBoundWeighted
public import TiltedIsing.Impl.RG.TorusFirstStepImageResidualSlotCosts

/-! # The marked lifted term with interior Gram costs

The signs, weights, image carrier and closing sums are
unchanged. The positive residual factor pays each interior column once
at its actual Gram bound of one, and uses its padded exceptional cost
only on the other columns (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann MeasureTheory
open scoped BigOperators Classical InnerProductSpace

/-- The joint image series with individual residual column costs. -/
theorem torusFirstStep_projectedSummand_slotJointImages {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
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
    {q t k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j))
    (Z : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → Fin (r + 1) → rgPeriodLattice T.basis)
    (Wl : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → ℝ)
    (wgt : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) →
        Fin (k + 1) → Fin (k + 1) → torusFirstStepModePeriodLattice T → ℝ)
    (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hWl : ∀ x, 1 ≤ Wl x) (hw : ∀ x i j γ, 1 ≤ wgt x i j γ)
    (hrow : ∀ x i j,
      Summable (fun γ => wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (Z x)
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (Z x)
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let C' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => C (rowIx i) (colIx j)
    let Γm := torusFirstStepModePeriodLattice T
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → Γm) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin t → Γm) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 (slot j) (o j) (β j)
    let line (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) := fast x.1 * ext x.2
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z x v).val) (rowIx i) (colIx j)) s h).det
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Scn (j : Fin (k + 1)) :=
      let b := firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))
      torusFirstStepPatchColumnGramCost (firstTreeCanonicalInputData L M (p b.1)).2.2
        b.2 Cg u CgP uP
    let Rres := Rc ^ (k + 1) * (∏ j, Scn j) +
      ∑ i, ∑ j, (Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)) * ρ i j
    let wt (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :
        TorusFirstStepMinorImageIndex Γm (k + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun m => wgt x m.1.1 m.1.2 m.2)
    Summable (fun x => Wl x * ‖line x‖) →
    ∃ residual : (Fin S.toList.length → Γm) × (Fin t → Γm) →
        TorusFirstStepMinorImageIndex Γm (k + 1) → ℂ,
      let value (i : Σ _ : (Fin S.toList.length → Γm) × (Fin t → Γm),
          TorusFirstStepMinorImageIndex Γm (k + 1)) := factor * (line i.1 * residual i.1 i.2)
      HasSum (fun i => if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γm) = 0 then value i else 0)
        (torusFirstStepBBFCoordinateSummand a C' (fun j => e (slot j)) U S h gen) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then value i else 0)
        (factor * ∑' x, line x * planar x) ∧
      Summable (fun i => Wl i.1 * wt i.1 i.2 * ‖value i‖) ∧
      (∑' i, Wl i.1 * wt i.1 i.2 * ‖value i‖) ≤ ‖factor‖ * ((∑' x, Wl x * ‖line x‖) * Rres) := by
  intro ST K C e C' Γm rowL colL fast ext line cube planar factor Rc n Scn Rres wt hline
  have Hres := fun x => torusFirstStep_projectedResidual_slotWeightedImage_integral F T hT L M D y
    hy0 hy1 hy2 p hi hsmall (Z x) Cg u W B hrep CgP uP WP BP hrepP S hS h hk
    a.blackVertex a.whiteVertex rowIx colIx (wgt x) ρ (hw x) (hrow x)
  dsimp only at Hres
  choose sig hsT hsP hsM hsB using Hres
  obtain ⟨-, hfast, -, hext, -⟩ := torusFirstStep_projectedLines_hasSum F T hT L M D y
    hy0 hy1 hy2 rB rW out p hi hsmall 0 rowL colL slot gen o ho
  have hfast' : HasSum fast (contractionCovarianceProduct C' h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact hfast
  have hwt : ∀ x m, 1 ≤ wt x m := by
    rintro x (_ | m)
    · exact le_refl _
    · exact hw x m.1.1 m.1.2 m.2
  have J := torusFirstStep_bbfCoordinateSummand_hasSum_of_jointImages a C' (fun j => e (slot j))
    U S h gen fast ext Wl sig wt (fun _ m => (torusFirstStepMinorClosing m : HexCoord ⧸ Γm) = 0)
    (fun _ m => torusFirstStepMinorClosing m = 0) planar Rres hWl hwt hline hfast' hext
    (fun x => ⟨hsM x, hsB x⟩) (fun x => by convert hsT x) (fun x => by convert hsP x; all_goals rfl)
  obtain ⟨j1, j2, j3, j4⟩ := J
  refine ⟨sig, ?_, ?_, j3, j4⟩
  · convert j1
  · convert j2

/-- The marked term estimate for independent spatial line weights and column costs. -/
theorem torusFirstStep_principalExact_markedBound_slotLineWeights [LinearOrder FieldOccurrence]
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
    let Scn (j : Fin (k + 1)) :=
      let b := firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))
      torusFirstStepPatchColumnGramCost (firstTreeCanonicalInputData L M (p b.1)).2.2
        b.2 Cg u CgP uP
    let Rres := Rc ^ (k + 1) * (∏ j, Scn j) +
      ∑ i, ∑ j, (Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)) * ρ i j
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
  have H := torusFirstStep_projectedSummand_slotJointImages F T hT L M D y hy0 hy1 hy2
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

/-- The marked term estimate with lifted weights and interior column costs. -/
theorem torusFirstStep_principalExact_liftedSlotBound [LinearOrder FieldOccurrence]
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
  intro n label idx role rowIx colIx slot o vT ST K C e rowL colL fast ext factor Rc Scn ρc ρ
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
    Real.exp (c * Real.sqrt (torusFirstStepPatternDist L M p
      (firstTreePatchEnum n (rowIx (contractionResidualBlack h (finCongr hk i)))).1
      (firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))).1
      (torusFirstStepModeCoordinates
        (((E.symm x).1 (firstTreePatchEnum n
            (rowIx (contractionResidualBlack h (finCongr hk i)))).1).val -
          ((E.symm x).1 (firstTreePatchEnum n
            (colIx (contractionResidualWhite h (finCongr hk j)))).1).val) + γ.val)))
  have hc2 : 0 ≤ 2 * c := by positivity
  have hWl (x : X) : 1 ≤ Wl x := by
    have h1 : (1 : ℝ) ≤ ∏ w, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDiam L M p w)) := by
      calc (1 : ℝ) = ∏ _w : Fin (r + 1), (1 : ℝ) := by simp
        _ ≤ _ := by
            gcongr with w
            exact Real.one_le_exp (mul_nonneg hc2 (Real.sqrt_nonneg _))
    have h2 : (1 : ℝ) ≤ ∏ l, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDist L M p
        (firstTreePatchEnum n (rowL l)).1 (firstTreePatchEnum n (colL l)).1 (x.1 l).val)) := by
      calc (1 : ℝ) = ∏ _l : Fin S.toList.length, (1 : ℝ) := by simp
        _ ≤ _ := by
            gcongr with l
            exact Real.one_le_exp (mul_nonneg hc2 (Real.sqrt_nonneg _))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hw (x : X) (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :
      1 ≤ wgt x i j γ := Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _))
  -- every line has sites at both ends
  have hne (l : Fin S.toList.length) : (torusFirstStepPatternSites L M p (src l)).Nonempty ∧
      (torusFirstStepPatternSites L M p (dst l)).Nonempty :=
    ⟨⟨_, torusFirstStep_white_mem_patternSites L M p _ (firstTreePatchEnum n (rowL l)).2⟩,
      ⟨_, torusFirstStep_black_mem_patternSites L M p _ (firstTreePatchEnum n (colL l)).2⟩⟩
  have hwrate (x : X) (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T)
      (hγ : γ ≠ 0) : rate ≤ Wl x * wgt x i j γ := by
    have H := torusFirstStep_liftedMarkedWeight_le F hT S hS src dst hends
      (torusFirstStepPatternSites L M p) hne c rate hc hrateN (E.symm x).1
      (firstTreePatchEnum n (rowIx (contractionResidualBlack h (finCongr hk i)))).1
      (firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))).1
      ⟨_, torusFirstStep_white_mem_patternSites L M p _
        (firstTreePatchEnum n (rowIx (contractionResidualBlack h (finCongr hk i)))).2⟩
      ⟨_, torusFirstStep_black_mem_patternSites L M p _
        (firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))).2⟩ γ hγ
    have hprod : Wl x = (∏ w, Real.exp (2 * c * Real.sqrt
          (finsetDiam torusFirstStepHexNorm (torusFirstStepPatternSites L M p w)))) *
        ∏ l, Real.exp (2 * c * Real.sqrt (finsetPairDist torusFirstStepHexNorm
          (torusFirstStepPatternSites L M p (src l)) (torusFirstStepPatternSites L M p (dst l))
          (torusFirstStepModeCoordinates
            (((E.symm x).1 (src l)).val - ((E.symm x).1 (dst l)).val)))) := by
      change _ * _ = _ * _
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [hZ x l]
      rfl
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
    torusFirstStep_projectedFastImage_patternWeightedRow T L M D y p hi aW c Wn hc hca' hW
      (E.symm x).1 _ _
  -- the weighted lines are summable
  let wl (l : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) : ℝ :=
    Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDist L M p
      (firstTreePatchEnum n (rowL l)).1 (firstTreePatchEnum n (colL l)).1 γ.val))
  have hF (l : Fin S.toList.length) : Summable (fun γ : torusFirstStepModePeriodLattice T =>
      wl l γ * ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖) := by
    have H := (torusFirstStep_projectedFastImage_patternWeightedRow T L M D y p hi aW (2 * c) Wn
      hc2 hca hW 0 (rowL l) (colL l)).1
    simpa only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_self, map_zero, zero_add] using H
  have hfastW := (jetKernelOneStep_fintype_product_rows
    (fun l γ => wl l γ *
      ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)
    (fun l => ∑' γ, wl l γ *
      ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    hF (fun _ => le_rfl)).1
  have hext : Summable (fun β => ‖ext β‖) :=
    (torusFirstStep_projectedLines_hasSum F T hT L M D y hy0 hy1 hy2
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
      p hi hsmall 0 rowL colL slot (fun j => vT (σ j)) o ho).2.2.1
  have hlineW : Summable (fun x : X => Wl x * ‖fast x.1 * ext x.2‖) := by
    refine ((Summable.mul_of_nonneg hfastW hext
      (fun _ => Finset.prod_nonneg fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun _ => norm_nonneg _)).mul_left
        (∏ w, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDiam L M p w)))).congr
        fun x => ?_
    simp only [Wl, wl, fast, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ring
  exact torusFirstStep_principalExact_markedBound_slotLineWeights F T hT L M D y hy0 hy1 hy2 p hi
    hsmall Cg u W B hrep CgP uP WP BP hrepP P hbal a S hS h hk m q σ E rate hrate wgt ρ Wl hWl hw
    hwrate hrow hlineW

end TiltedIsing.Impl.RG
