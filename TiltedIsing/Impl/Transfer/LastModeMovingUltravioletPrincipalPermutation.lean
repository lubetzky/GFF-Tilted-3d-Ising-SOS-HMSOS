-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipalAssignment
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
import all TiltedIsing.Impl.RG.FirstStepFamilyVectors

/-! # Signed principal histories on a common ordered output support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The principal equality with fixed output words on the torus and in
the planar window. The two exterior ordering signs are independent of the
slot permutation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModePrincipalPermutationEquality
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} (T : RGTorusShape)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (D : TorusFirstStepCutoff)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.1 fast.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (y : Fin 3 → ℂ)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) : Prop :=
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let q := firstTreeRoleCount role .fastBlack
    let k := firstTreeRoleCount role .external
    let rows (i : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hbal i))
    let cols (j : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hbal j))
    let slot (j : Fin k) := label (firstTreeRoleExternalSlot role hbal j)
    let o (j : Fin k) := !(slot j).2
    ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
      (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
      (x : Fin k → HexCoord) (δ : Fin k → rgPeriodLattice T.basis)
      (sites : ℕ ≃ HexCoord) {d dW : ℕ}
      (gT : Fin k → Fin (2 * d)) (gW : Fin k → Fin (2 * dW))
      (σ : Equiv.Perm (Fin k)),
    Function.Injective gW →
    (∀ j, firstTreeWindowOutput sites dW (gW (σ j)) =
      torusFirstStepImageOutputOccurrence (x j + (δ j).val, o j)) →
    let Sz v := (Sc v).translate (Z v).val
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((Sc (cols j).1).black l + (Z (cols j).1).val)
        ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
    let CP := (firstStepFamilyPatchCovariance Sz bulk member).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let e j := firstStepFamilyPatchConvolutionVector Sz bulk member 1
      (firstTreeWindowSite sites dW) (slot j)
    let ext := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.1) (Real.sqrt D.cutoff.d.1)
      (fun v => (Sc v).black) (fun v => (Sc v).white)
      (slot j) (o j) (x j) (Z (slot j).1.1) (δ j)
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) /
          (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let UT := Finset.univ.image gT
    let UW := Finset.univ.image gW
    let coordT (f : Fin k → Fin (2 * d)) :=
      (monomialBasis d).coord UT (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1))
    let coordW :=
      (monomialBasis dW).coord UW (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (gW j) 1))
    (∏ j, torusFirstStepImageVertexPhase y (x j, o j)) * ΦT *
      ((a.wickSign * (contractionHistorySign h : ℂ)) * (contractionCovarianceProduct CT h * ext) *
        residual * coordT (gT ∘ σ)) =
      (∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ j)) * ΦP *
        torusFirstStepBBFCoordinateSummand a CP e UW S h (gW ∘ σ) * (coordT gT * coordW)

set_option backward.isDefEq.respectTransparency false in
/-- Read the principal-image identity on a fixed exterior basis while
summing over permutations assigning its physical generators to slots.
Both sides have the same permutation sign (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_principalImage_eq_planarOnPermutation
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.1 fast.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (hw : bulk.weights = D.cutoff.weights) (hd : C.scale = D.cutoff.d.1)
    (hm : ∀ k, bulk.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k)
    (hf : ∀ x, bulk.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
    LastModePrincipalPermutationEquality T Q L M p hi D fast z bulk member y Z := by
  have heq := lastMode_movingBBF_principalImage_eq_planarOnAssignment A T hT
    Q L M p hi hsmall D hprofile fast z bulk member hw hd hm hf y hy₀ hy₁ hy₂ Z
  unfold LastModePrincipalPermutationEquality
  intro n Sc K label idx P role hbal q k rows cols slot o a S h x δ sites d dW gT gW σ hgW hgLift
    Sz CT CP e ext residual ΦT ΦP UT UW coordT coordW
  have himage : Finset.univ.image (gW ∘ σ) = UW := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]
  have hterm := heq P hbal a S h x δ sites (gW ∘ σ) (hgW.comp σ.injective) hgLift
  dsimp only at hterm
  rw [himage] at hterm
  have hTsign : coordT (gT ∘ σ) = (σ.sign : ℂ) * coordT gT := monomialCoord_perm gT σ UT
  have hWsign :
      (monomialBasis dW).coord UW
          (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single ((gW ∘ σ) j) 1)) =
        (σ.sign : ℂ) * coordW := monomialCoord_perm gW σ UW
  rw [hWsign] at hterm
  change (∏ j, torusFirstStepImageVertexPhase y (x j, o j)) * ΦT *
      ((a.wickSign * (contractionHistorySign h : ℂ)) * (contractionCovarianceProduct CT h * ext) *
        residual) =
    (∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ j)) * ΦP *
      torusFirstStepBBFCoordinateSummand a CP e UW S h (gW ∘ σ) * ((σ.sign : ℂ) * coordW) at hterm
  have hsq : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
  rw [hTsign]
  calc
    _ = ((∏ j, torusFirstStepImageVertexPhase y (x j, o j)) * ΦT *
          ((a.wickSign * (contractionHistorySign h : ℂ)) * (contractionCovarianceProduct CT h * ext) *
            residual)) * ((σ.sign : ℂ) * coordT gT) := by ac_rfl
    _ = ((∏ j, torusFirstStepImageBoundaryCharacter T y (o j) (δ j)) * ΦP *
          torusFirstStepBBFCoordinateSummand a CP e UW S h (gW ∘ σ) * (coordT gT * coordW)) *
          ((σ.sign : ℂ) * (σ.sign : ℂ)) := by
      rw [hterm]
      ac_rfl
    _ = _ := by rw [hsq, mul_one]

/-- Every lifted physical output word has window labels, with the window
size fixed by the support of the word. Distinct occurrences give distinct
labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOutput_exists_windowLabels
    (sites : ℕ ≃ HexCoord) {k : ℕ} (v : Fin k → HexVertex) :
    let word := torusFirstStepImageOutputOccurrence ∘ v
    let d := firstTreeSupportWindowSize sites (Finset.univ.image word)
    ∃ g : Fin k → Fin (2 * d),
      firstTreeWindowOutput sites d ∘ g = word ∧
      (Function.Injective word → Function.Injective g) := by
  intro word d
  have hphys : FirstTreePhysicalSupport (Finset.univ.image word) := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    rcases hv : v j with ⟨x, b⟩
    cases b <;> simp [word, hv, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
  have hmem j : word j ∈ firstTreeWindowSupport sites d :=
    firstTreePhysicalSupport_subset_window sites (Finset.univ.image word) hphys
      (Finset.mem_image_of_mem word (Finset.mem_univ j))
  have hex j : ∃ g : Fin (2 * d), firstTreeWindowOutput sites d g = word j := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (hmem j)
    exact ⟨g, hg⟩
  choose g hg using hex
  exact ⟨g, funext hg, fun hinj i j h => hinj (by rw [← hg i, ← hg j, h])⟩

/-- In the lifted planar BBF sum a slot of the wrong colour gives a zero
summand. Thus the same colour filter can be used as in the torus assignment
sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarBBFCoordinateSummand_eq_zero_of_colour
    {V ι : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {C : FirstStepFamilyConstants}
    (P : ∀ v, SelectedPatchSupport (n v) (t v)) (bulk : FirstStepFamilyData ι C) (member : ι)
    {q d k : ℕ} (a : GaussianOccurrenceFamily V (q + q + k)) (X : Matrix (Fin q) (Fin q) ℂ)
    (l : Fin k → FirstTreePatchLabel n) (sites : ℕ ≃ HexCoord)
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (h : ContractionHistory q S.toList.length) (g : Fin k → Fin (2 * d))
    (j : Fin k) (x : HexVertex) (hx : firstTreeWindowOutput sites d (g j) =
      torusFirstStepImageOutputOccurrence x) (hc : x.2 ≠ !(l j).2) :
    torusFirstStepBBFCoordinateSummand a X
      (firstStepFamilyPatchConvolutionVector P bulk member 1 (firstTreeWindowSite sites d) ∘ l)
      U S h g = 0 := by
  have hcolour := congrArg Prod.fst hx
  have hz : firstStepFamilyPatchConvolutionVector P bulk member 1 (firstTreeWindowSite sites d)
      (l j) (g j) = 0 := by
    by_cases ht : (g j).val < d
    · have hl : (l j).2 = false := by
        cases ho : x.2 <;> cases hs : (l j).2 <;>
          simp_all [firstTreeWindowOutput, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
      rw [firstStepFamilyPatchConvolutionVector, ite_eq_right (by simp [hl]),
        firstTreeTwoColourVector_apply_lt _ _ _ ht]
    · have hl : (l j).2 = true := by
        cases ho : x.2 <;> cases hs : (l j).2 <;>
          simp_all [firstTreeWindowOutput, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
      rw [firstStepFamilyPatchConvolutionVector, ite_eq_left hl,
        firstTreeTwoColourVector_apply_ge _ _ _ (Nat.le_of_not_gt ht)]
  rw [torusFirstStepBBFCoordinateSummand, Finset.prod_eq_zero (Finset.mem_univ j) hz,
    mul_zero, zero_mul]

end TiltedIsing.Impl.Transfer
