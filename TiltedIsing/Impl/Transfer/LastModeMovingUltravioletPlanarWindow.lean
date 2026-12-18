-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarLift

/-! # The moving planar cumulant in reference labels with external fields -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Transport the actual moving planar cumulant of the independently
translated inputs to the labels of the reference tuple. Keeping the
window arbitrary preserves every external coefficient and its sign
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarSourceCumulant_liftReference
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    {d r : ℕ} (c : ℝ) (site : Fin d → HexCoord)
    (Z : Fin (r + 1) → HexCoord) (p p' : Fin (r + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (p v).1.1.1)
    (hb : ∀ v, (p' v).2 = (p v).2) :
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2.translate (Z v)
    let e := firstStepFamilyPatchOriginalExternal patch D member c site
    firstStepFamilyCanonicalSourceCumulant Q L M D member (fun _ => 1) c site p' =
      gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance patch D member)
        (fun v => firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (p v) •
          ((firstTreeCanonicalSourceWord L M (p v)).map (fun z => ExteriorAlgebra.ι ℂ
            (firstTreePatchFullVector e (⟨v, z.1⟩, z.2)))).prod) := by
  intro patch e
  let S v := (firstTreeCanonicalInputData L M (p v)).2.2
  let S' v := (firstTreeCanonicalInputData L M (p' v)).2.2
  let hs v := firstBulkCanonicalSupport_translate L L M M
    (p v).1 (p' v).1 (p v).2 (p' v).2 (Z v) (hp v)
  let E v := firstBulkTranslatedSlotMap (S v) (S' v) (firstBulkFourierShift (Z v)) (hs v)
  let ew v j := (E v (j, true)).1
  let eb v j := (E v (j, false)).1
  have hc (v) : firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (p' v) =
      firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (p v) := by
    have he := firstBulkCanonicalCoefficient_translate Q D.weights (fun _ => 1)
      (p v).1 (p' v).1 (p v).2 (Z v) (hp v)
    change firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) ((p' v).1, (p' v).2) = _
    rw [hb]
    exact he
  have hblack (v j) : selectedPatchFourierCoord (-(S' v).black (eb v j)) =
      selectedPatchFourierCoord (-(patch v).black j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).1 j]
    change _ = selectedPatchFourierCoord (-((S v).black j + Z v))
    rw [selectedPatchFourierCoord_neg_add]
  have hwhite (v j) : selectedPatchFourierCoord (-(S' v).white (ew v j)) =
      selectedPatchFourierCoord (-(patch v).white j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).2 j]
    change _ = selectedPatchFourierCoord (-((S v).white j + Z v))
    rw [selectedPatchFourierCoord_neg_add]
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate patch S' ew eb D member c
    site 0 hblack hwhite (fun v => firstTreeCanonicalSourceWord L M (p v))
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (p v))
  have hmap (v z) : firstBulkPatchWordMap ew eb v z = E v z := by
    apply Prod.ext
    · rcases z with ⟨j, b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S v) (S' v) _ (hs v) z).symm
  simp only [hmap, add_zero] at he
  unfold firstStepFamilyCanonicalSourceCumulant
  dsimp only
  simp_rw [hc]
  convert he using 1
  congr 1
  funext v
  congr 1
  have hword := firstBulkCanonicalWord_prod_translate L L M M (p v).1 (p' v).1
    (p v).2 (p' v).2 (Z v) (hp v) (fun z =>
      firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S' D member c site) (⟨v, z.1⟩, z.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

/-- Resolve an actual coefficient of the moving planar logarithmic
series into signed BBF histories on the independently lifted reference
patches. The same array of external labels enters the exterior
coordinate and the class-balanced convolution, with the original
factorial and one determinant per input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarWindowCoordinate_eq_bbfSum_of_patchDet
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (i.2 v).1.1.1)
    (hb : ∀ v, (p' v).2 = (i.2 v).2)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2 * d))) :
    let patch v := (firstTreeCanonicalInputData L M (i.2 v)).2.2.translate (Z v)
    let coeff v := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 v)
    let cov := firstStepFamilyPatchCovariance patch D member
    let words := firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    (∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det ≠ 0) →
    (monomialBasis d).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) 1 site ⟨i.1, p'⟩) =
      (∏ v, firstTreeCanonicalWordPhase L M (i.2 v) *
        (coeff v / (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det)) *
        torusFirstStepBBFCoordinateSum cov (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx
          (firstStepFamilyPatchConvolutionVector patch D member 1 site ∘ label) U /
        ((i.1 + 1).factorial : ℂ) := by
  intro patch coeff cov words label idx hdet
  let e := firstStepFamilyPatchOriginalExternal patch D member 1 site
  let phase v := firstTreeCanonicalWordPhase L M (i.2 v)
  have hword (v : Fin (i.1 + 1)) :
      coeff v • ((firstTreeCanonicalSourceWord L M (i.2 v)).map
        (fun z => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, z.1⟩, z.2)))).prod =
        phase v • (coeff v • firstTreePatchFullInput e v) := by
    have he := firstTreeCanonicalWordPhase_spec L M (i.2 v) _
      (fun z => firstTreePatchFullVector e (⟨v, z.1⟩, z.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      ← ExteriorAlgebra.ιMulti_apply] at he
    rw [he, smul_comm]
    rfl
  have hsource : firstStepFamilyCanonicalSourceCumulant Q L M D member
      (fun _ => 1) 1 site p' =
        (∏ v, phase v) • firstStepFamilyPatchCumulant patch D member coeff
          (firstStepFamilyPatchConvolutionVector patch D member 1 site) := by
    rw [lastMode_movingPlanarSourceCumulant_liftReference Q L M D member 1 site Z i.2 p' hp hb]
    change gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance patch D member)
      (fun v => coeff v • ((firstTreeCanonicalSourceWord L M (i.2 v)).map
        (fun z => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, z.1⟩, z.2)))).prod) = _
    simp_rw [hword]
    have hdet' (v) (hv : coeff v ≠ 0) : (selectedPatchMatrix (patch v) D.weights).det ≠ 0 := by
      dsimp only [patch]
      rw [selectedPatchMatrix_translate]
      exact hdet v hv
    rw [firstTreeCovarianceCumulant_smul_inputs,
      firstStepFamilyPatchOriginalCumulant_eq patch D member 1 site coeff hdet']
  rw [firstStepFamilyCanonicalSourceSeriesTerm, hsource, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold firstStepFamilyPatchCumulant
  rw [← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even _))]
  simp only [phase, cov, words, label, idx, patch, Function.comp_def, Finset.prod_mul_distrib, div_eq_mul_inv]
  simp_rw [selectedPatchMatrix_translate]
  ring

end TiltedIsing.Impl.Transfer
