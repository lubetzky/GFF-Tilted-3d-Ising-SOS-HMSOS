-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedPrefactors

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSelectedImages
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Exactly closing BBF images of the moving sampled ultraviolet kernel -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG MeasureTheory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- At coherent input and output lifts, the principal image of a regular
sampled BBF summand is the moving planar BBF summand, with its row,
column and exterior phases and both exterior ordering coordinates.

Statement for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The fast line uses the
moving sampled family. The exterior line uses the physical cutoff at
the same bare weight. The regular chart hypotheses identify the selected
patch columns. The unit twist and the coherent periods specify the
phases, and the planar readout uses the window labels of the lifted
outputs. The identity holds for every residual size. -/
theorem hmsosSampledUVProjectedSummand_planarLift {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (F₀ : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F₀.toSmall.s₀.val F₀.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F₀ z x‖))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {q t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory q S.toList.length)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (UW : Finset (Fin (2 * dW))) (k : Fin t → Fin (2 * dW))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (δ : Fin t → rgPeriodLattice T.basis)
    (hk : ∀ j, firstTreeWindowOutput sites dW (k j) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2))
    (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (β : Fin t → torusFirstStepModePeriodLattice T)
    (hγ : ∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1))
    (hβ : ∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let rows (i : Fin q) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin q) := firstTreePatchEnum n (colIx j)
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let fast := ∏ l,
      let i := firstTreePatchEnum n (rowL l)
      let j := firstTreePatchEnum n (colL l)
      ∑ b, K j.1 b j.2 * hmsosSampledUVPairImage T F₀ z y ((Sc j.1).black b)
        ((Sc i.1).white i.2) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin q) :=
      (τ (R ((Sz (firstTreePatchEnum n (rowIx i)).1).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin q) := τ (R (Z (firstTreePatchEnum n (colIx j)).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
        (firstTreePatchEnum n (colIx j)).2
    let CP := torusFirstStepImageGaugeMatrix gB gW CW
    let planar := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex CP s h).det
    let g (j : Fin t) := torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1)
        (Z (slot j).1.1).val (slot j).1.2 (slot j).2 ((o j).1 + (δ j).val) *
      torusFirstTreesPlanarOutputSign (k j)
    let coordT := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    let coordW := (monomialBasis dW).coord UW
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (k j) 1))
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) * coordT
    factor * (fast * ext * planar) * coordW =
      coordT * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j)) UW S h k) := by
  intro n Sc rowL colL rows cols K fast ext Sz CW eW τ R gB gW CP planar g coordT coordW factor
  have hfast : fast = contractionCovarianceProduct CP h := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    refine Finset.prod_congr rfl fun l _ => ?_
    have H := hmsosSampledUVProjectedSelected_eq_at_lifts F T hT L M F₀ z hs
      D.cutoff.weights y hy0 (fun i => by fin_cases i <;> simp [hy0, hy1, hy2]) p hi hsmall Z
      (firstTreePatchEnum n (rowL l)) (firstTreePatchEnum n (colL l)) (γ l)
      (by rw [hγ l]; rfl)
    convert H using 1
    dsimp only [CP, torusFirstStepImageGaugeMatrix, gB, gW, CW, Sz, rows, cols,
      rowL, colL, Sc, τ, R]
    simp only [selectedPatchMatrix_translate]
    simp only [SelectedPatchSupport.translate]
    ring
  have hext : ext = ∏ j, g j * eW (slot j) (k j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hβ j, torusFirstStep_projectedExternalImage_shift]
    have H := torusFirstStep_projectedExternal_zeroImage F T hT L M D hprofile y hy0 hy1 hy2
      p hi hsmall Z (slot j) _ sites dW (k j) (hk j)
    simpa only [one_mul] using H
  have hgauge := torusFirstStep_bbfCoordinateSummand_gauge a CW gB gW (fun j => eW (slot j)) g
    (fun _ => 1) UW S h k
  simp only [Finset.prod_const_one, mul_one] at hgauge
  rw [← hgauge]
  unfold torusFirstStepBBFCoordinateSummand
  rw [← show CP = torusFirstStepImageGaugeMatrix gB gW CW from rfl, ← hfast, ← hext]
  dsimp only [planar, factor]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A moving sampled BBF summand with empty residual is the common
torus and exactly closing image sum. There is no residual image to
mark. The actual selected fast lines and physical exterior lines
account for the entire signed coefficient. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedSummand_emptyResidual
    {Ξ : Type} [TopologicalSpace Ξ]
    (G : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (m : Dimers.PlaneHoneycombMatching)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (D : TorusFirstStepCutoff)
    {r d q t : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory q S.toList.length) (hk : q - S.toList.length = 0)
    (rows cols : Fin q → Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1)
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L m (p v)).1))
    (U : Finset (Fin (2 * d)))
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j))
:
    let n v := (firstTreeCanonicalInputData L m (p v)).1
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L m (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Γ := torusFirstStepModePeriodLattice T
    let X := (Fin S.toList.length → Γ) × (Fin t → Γ)
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
        ((firstTreePatchEnum n).symm (rows i)) ((firstTreePatchEnum n).symm (cols j))
    let rowL l := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL l := cols ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let tree l (γ : Γ) := ∑ v, K (colL l).1 v (colL l).2 *
      hmsosSampledUVPairImage T F z y ((P (colL l).1).black v) ((P (rowL l).1).white (rowL l).2) γ
    let ext j := torusFirstStepProjectedExternalImage T L m D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j)
    let e j := torusFirstTreesTransformExternal
      K
      (torusFirstTreesPhysicalExternalVector ST D y
        (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) out) (slot j)
    let fast (γ : Fin S.toList.length → Γ) := ∏ l, tree l (γ l)
    let exterior (γ : Fin t → Γ) := ∏ j, ext j (γ j)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    Summable (fun x : X => ‖factor * (fast x.1 * exterior x.2)‖) ∧
      HasSum (fun x : X => factor * (fast x.1 * exterior x.2))
        (torusFirstStepBBFCoordinateSummand a CT e U S h gen) := by
  intro n P ST K Γ X CT rowL colL tree ext e fast exterior factor
  have htree (l : Fin S.toList.length) :
      Summable (fun γ => ‖tree l γ‖) ∧ HasSum (tree l) (CT
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l))) := by
    have H := hmsosSampledUVProjectedSelected_images G T hT L m F z hs D.cutoff.weights
      y hy₀ hy p hi hsmall 0 (rowL l) (colL l)
    exact ⟨by simpa only [tree, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero] using H.1,
      by simpa only [tree, CT, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero] using H.2.1⟩
  have hext (j : Fin t) : Summable (fun γ => ‖ext j γ‖) ∧ HasSum (ext j) (e j (gen j)) :=
    torusFirstStep_projectedExternal_images T L m D y _ _ out
      p hi 0 (slot j) (gen j) (o j) (ho j)
  have hFast : HasSum fast (contractionCovarianceProduct CT h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact jetWick_split_product_hasSum tree _ (fun l => (htree l).1) (fun l => (htree l).2)
  have hExterior : HasSum exterior (∏ j, e j (gen j)) :=
    jetWick_split_product_hasSum ext _ (fun j => (hext j).1) (fun j => (hext j).2)
  have hLine : Summable (fun x : X => ‖fast x.1 * exterior x.2‖) := by
    apply summable_norm_mul_prod_of_summable_norm
    · simp only [fast, norm_prod]
      exact (jetKernelOneStep_fintype_product_rows (fun l γ => ‖tree l γ‖)
        (fun l => ∑' γ, ‖tree l γ‖)
        (fun _ _ => norm_nonneg _) (fun l => (htree l).1) (fun _ => le_rfl)).1
    · simp only [exterior, norm_prod]
      exact (jetKernelOneStep_fintype_product_rows (fun j γ => ‖ext j γ‖)
        (fun j => ∑' γ, ‖ext j γ‖)
        (fun _ _ => norm_nonneg _) (fun j => (hext j).1) (fun _ => le_rfl)).1
  have hResidual : ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det = 1 := by
    have emptyResidual : IsEmpty (Fin (q - S.toList.length)) := by
      rw [hk]
      infer_instance
    simp [Matrix.det_isEmpty, Measure.real, Real.volume_Icc_pi]
  refine ⟨by simpa only [norm_mul] using hLine.mul_left ‖factor‖, ?_⟩
  convert (hFast.mul hExterior hLine.of_norm).mul_left factor using 1
  unfold torusFirstStepBBFCoordinateSummand
  rw [hResidual]
  dsimp only [factor]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVPrincipalPhase_of_prefactors [LinearOrder FieldOccurrence]
    (T : RGTorusShape)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (y : Fin 3 → ℂ) (Z : Fin (r + 1) → HexCoord)
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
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
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (xo : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (ow : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) → HexCoord)
    (how : ∀ j, ow j = Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) (σ j))
    (hcol : ∀ j, (firstTreeInputSlotLabel
        (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))
        (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          hbal j)).2 = !q.1 (σ j)) :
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
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let g (j : Fin (firstTreeRoleCount role .external)) :=
      torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2
        (slot j).2 (ow j) * torusFirstTreesPlanarOutputSign (genW (σ j))
    let vT := torusFirstStepImageRowGenerator T m q
    let legSign := (monomialBasis (torusFirstStepSiteCount T)).coord
        (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((vT ∘ σ) j) 1)) *
      (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((genW ∘ σ) j) 1))
    let ΦT := prefactors.torus
    let ΦP := prefactors.plane
    torusFirstStepImageTorusRowPhase T y m q * ΦT * legSign *
        (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
      ((∏ j, torusFirstStepImageTwist T y m q.1 j (xo j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP := by
  dsimp only
  have hgen := torusFirstStep_principalImage_phaseProduct T y
    (fun v => (firstTreeCanonicalInputData L M (p v)).1)
    (fun v => (firstTreeCanonicalInputData L M (p v)).2.1)
    (fun v => (firstTreeCanonicalInputData L M (p v)).2.2) Z P hbal m q hq xo sites dW genW
    hgenW hk σ ow how hcol
  have hpre := prefactors.transport
  dsimp only [hmsosSampledUVSlotProduct] at hgen hpre
  rw [← hpre, show ∀ a b c d : ℂ, a * b * c * d = b * (a * c * d) from fun a b c d => by ring,
    hgen]
  ring

/-- The regular principal image, including transported input prefactors
and output signs, has the corresponding sampled planar BBF value
multiplied by the boundary character of the output lifts. This uses
the slot phase identity independently of the choice of fast kernel.
A colour mismatch makes both summands vanish. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPrincipalTerm_eq_of_prefactors [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (F₀ : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F₀.toSmall.s₀.val F₀.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F₀ z x‖))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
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
    (x : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (β : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) → torusFirstStepModePeriodLattice T) :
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
    let δ (j : Fin (firstTreeRoleCount role .external)) :=
      Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j)
    let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
    (∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) →
    (∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) →
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let fast := ∏ l,
      let i := firstTreePatchEnum n (rowL l)
      let j := firstTreePatchEnum n (colL l)
      ∑ b, K j.1 b j.2 * hmsosSampledUVPairImage T F₀ z y
        ((Sc j.1).black b) ((Sc i.1).white i.2) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.val)
      (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j) (β j)
    let Sz v := (Sc v).translate (Z v).val
    let rows (i : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (colIx j)
    let CW : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB i := (τ (R ((Sz (rows i).1).white (rows i).2)))⁻¹
    let gW j := τ (R (Z (cols j).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2
    let planar := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex
        (torusFirstStepImageGaugeMatrix gB gW CW) s h).det
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let vT := torusFirstStepImageRowGenerator T m q
    let ΦT := prefactors.torus
    let ΦP := prefactors.plane
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    torusFirstStepImageTorusRowPhase T y m q * ΦT * (factor * (fast * ext * planar)) =
      (((∏ j, torusFirstStepImageTwist T y m q.1 j (x j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
          (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) := by
  intro n Sc label idx role rowIx colIx slot δ o hγ hβ rowL colL K fast ext Sz rows cols CW
    τ R gB gW planar eW vT ΦT ΦP factor
  let g (j : Fin (firstTreeRoleCount role .external)) :=
    torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1)
      (Z (slot j).1.1).val (slot j).1.2 (slot j).2 ((o j).1 + (δ j).val) *
        torusFirstTreesPlanarOutputSign (genW (σ j))
  have hk' (j : Fin (firstTreeRoleCount role .external)) :
      firstTreeWindowOutput sites dW (genW (σ j)) =
        torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2) := by
    simp only [torusFirstStepImageOutputOccurrence, o, δ]
    rw [torusFirstStepLegRep_add_shift, hk (σ j)]
    rfl
  by_cases hcol : ∀ j, (slot j).2 = !q.1 (σ j)
  · let coordT := (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    let coordW := (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (genW (σ j)) 1))
    let entry := torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
      (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j))
    have H2 : factor * (fast * ext * planar) * coordW =
        coordT * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) * entry) :=
      hmsosSampledUVProjectedSummand_planarLift F T hT L M D hprofile F₀ z hs y hy0 hy1 hy2
        p hi hsmall a rowIx colIx slot (Finset.univ.image (vT ∘ σ)) S h (vT ∘ σ) o
        sites dW (Finset.univ.image (genW ∘ σ)) (genW ∘ σ) Z δ hk' γ β hγ hβ
    have hsq : coordW * coordW = 1 := by
      rw [← pow_two]
      exact monomialCoord_image_sq (genW ∘ σ) (hgenW.comp σ.injective)
    have hentry : factor * (fast * ext * planar) =
        coordT * coordW * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) * entry := by
      calc
        _ = (factor * (fast * ext * planar)) * (coordW * coordW) := by rw [hsq, mul_one]
        _ = (factor * (fast * ext * planar) * coordW) * coordW := by ring
        _ = _ := by rw [H2]; ring
    have H3 := sampledUVPrincipalPhase_of_prefactors T L M p y (fun v => (Z v).val)
      prefactors P hbal m q hq x sites dW genW hgenW hk σ (fun j => (o j).1 + (δ j).val)
      (fun j => torusFirstStepLegRep_add_shift T m q x (σ j)) hcol
    dsimp only at H3
    simp only [Function.comp_apply] at H3
    change _ = _ * entry
    rw [hentry]
    calc
      _ = (torusFirstStepImageTorusRowPhase T y m q * ΦT * (coordT * coordW) *
          (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j)) * entry := by ring
      _ = _ := by congr 1
  · obtain ⟨j, hj⟩ := not_forall.mp hcol
    have hm : (slot j).2 = (o j).2 := by
      change (slot j).2 = q.1 (σ j)
      cases hslot : (slot j).2 <;> cases hleg : q.1 (σ j) <;>
        simp [hslot, hleg] at hj ⊢
    have hExt : ext = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (torusFirstStepProjectedExternalImage_eq_zero_of_colour T L M D y _ _ p hi 0
        (slot j) (o j) (β j) hm)
    have hZero := torusFirstStepProjectedExternalImage_eq_zero_of_colour T L M D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi Z (slot j)
      ((o j).1 + (δ j).val, (o j).2) 0 hm
    have hLift := torusFirstStep_projectedExternal_zeroImage F T hT L M D hprofile y hy0 hy1 hy2
      p hi hsmall Z (slot j) ((o j).1 + (δ j).val, (o j).2) sites dW (genW (σ j)) (hk' j)
    simp only [one_mul] at hLift
    have hg : g j ≠ 0 := by
      unfold g
      apply mul_ne_zero
      · apply norm_ne_zero_iff.mp
        rw [torusFirstStepProjectedExternalPhase_norm]
        exact one_ne_zero
      · unfold torusFirstTreesPlanarOutputSign
        split_ifs <;> simp
    have hSlot : eW (slot j) (genW (σ j)) = 0 := by
      apply (mul_eq_zero.mp (show g j * eW (slot j) (genW (σ j)) = 0 from
        hLift.symm.trans hZero)).resolve_left hg
    have hEntry : torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
        (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) = 0 := by
      unfold torusFirstStepBBFCoordinateSummand
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hSlot]
      simp
    rw [hExt, hEntry]
    simp

end TiltedIsing.Impl.Transfer

end
