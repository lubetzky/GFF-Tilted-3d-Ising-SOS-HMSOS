-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepReindex
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # The planar fibre in the slot labels of a reference lift

The planar fibre of a regular torus tuple consists of the canonical tuples whose
patterns are independent period translates of one reference tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the lifts of the inputs). The canonical patch data of a translated
pattern need not be the translate of the reference data index by index (thin
inputs are enumerated by an arbitrary bijection), so the comparison with the torus
expansion, which uses the reference slot labels, needs every lift written in the
reference labels.

* `torusFirstStep_canonicalSourceCumulant_liftReference`: the canonical source
  cumulant of a tuple of independently translated inputs is the original-word
  cumulant of the REFERENCE words, coefficients and slot labels, with each
  reference patch translated by its own shift. This is the per-input version of
  `firstBulkCanonicalSourceCumulant_translate` (which uses one common shift).
* `torusFirstStep_canonicalSourceCumulant_lift_eq_patch`: the same after the
  selected-matrix transformation, with the canonical phases of the REFERENCE
  inputs (`firstTreeCanonicalWordPhase`).
* `torusFirstStepBulkLiftedBBFSum` and
  `torusFirstStep_bulkOrderedTuple_lift_eq_liftedBBFSum`: every bulk tuple on the
  planar fibre is the reference BBF expression with translated patches; the
  phases, coefficients, determinants, words and slot labels are those of the
  reference tuple.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

theorem selectedPatchFourierCoord_neg_add (x a : HexCoord) :
    selectedPatchFourierCoord (-(x + a)) =
      selectedPatchFourierCoord (-x) + firstBulkFourierShift a := by
  unfold firstBulkFourierShift selectedPatchFourierCoord
  ext <;> simp <;> ring

/-- **Per-input lifts in the reference labels.** If every input of `p'` is the
input of `p` translated by its own vector `z i` (with the same thin/fat label),
the canonical source cumulant of `p'` is the original-word cumulant with the
words, coefficients and slot labels of `p` and with each reference patch
translated by `z i`. -/
theorem torusFirstStep_canonicalSourceCumulant_liftReference
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (z : Fin (r+1) → HexCoord)
    (p p' : Fin (r+1) → FirstTreeCanonicalInput)
    (hp : ∀ i, (p' i).1.1.1 = rgTranslatePlanarEdge (z i) '' (p i).1.1.1)
    (hb : ∀ i, (p' i).2 = (p i).2) :
    let S'' := fun i => (firstTreeCanonicalInputData L M (p i)).2.2.translate (z i)
    firstTreeCanonicalSourceCumulant Q L M D twist ζ radius c site p' =
      gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S'' D)
        (fun i => firstTreeCanonicalInputCoefficient Q D.weights twist (p i) •
          ((firstTreeCanonicalSourceWord L M (p i)).map (fun x => ExteriorAlgebra.ι ℂ
            (firstTreePatchFullVector (firstTreePatchOriginalExternal S'' D ζ radius c site)
              (⟨i,x.1⟩,x.2)))).prod) := by
  intro S''
  let S := fun i => (firstTreeCanonicalInputData L M (p i)).2.2
  let S' := fun i => (firstTreeCanonicalInputData L M (p' i)).2.2
  let hs := fun i => firstBulkCanonicalSupport_translate L L M M
    (p i).1 (p' i).1 (p i).2 (p' i).2 (z i) (hp i)
  let e := fun i => firstBulkTranslatedSlotMap (S i) (S' i) (firstBulkFourierShift (z i)) (hs i)
  let ew := fun i j => (e i (j,true)).1
  let eb := fun i j => (e i (j,false)).1
  have hc (i) : firstTreeCanonicalInputCoefficient Q D.weights twist (p' i) =
      firstTreeCanonicalInputCoefficient Q D.weights twist (p i) := by
    have he := firstBulkCanonicalCoefficient_translate Q D.weights twist
      (p i).1 (p' i).1 (p i).2 (z i) (hp i)
    change firstTreeCanonicalInputCoefficient Q D.weights twist ((p' i).1,(p' i).2) =
      firstTreeCanonicalInputCoefficient Q D.weights twist ((p i).1,(p i).2)
    rw [hb]
    exact he
  have hbl : ∀ i j, selectedPatchFourierCoord (-(S' i).black (eb i j)) =
      selectedPatchFourierCoord (-(S'' i).black j) + 0 := by
    intro i j
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).1 j]
    change _ = selectedPatchFourierCoord (-((S i).black j + z i))
    rw [selectedPatchFourierCoord_neg_add]
  have hwh : ∀ i j, selectedPatchFourierCoord (-(S' i).white (ew i j)) =
      selectedPatchFourierCoord (-(S'' i).white j) + 0 := by
    intro i j
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).2 j]
    change _ = selectedPatchFourierCoord (-((S i).white j + z i))
    rw [selectedPatchFourierCoord_neg_add]
  have he := firstBulkOriginalWordCumulant_reindex_translate S'' S' ew eb D ζ radius c site 0
    hbl hwh (fun i => firstTreeCanonicalSourceWord L M (p i))
    (fun i => firstTreeCanonicalInputCoefficient Q D.weights twist (p i))
  have hmap (i x) : firstBulkPatchWordMap ew eb i x = e i x := by
    apply Prod.ext
    · rcases x with ⟨j,b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S i) (S' i) _ (hs i) x).symm
  simp only [hmap, add_zero] at he
  unfold firstTreeCanonicalSourceCumulant
  dsimp only
  simp_rw [hc]
  convert he using 1
  congr 1
  funext i
  congr 1
  have hword := firstBulkCanonicalWord_prod_translate L L M M (p i).1 (p' i).1
    (p i).2 (p' i).2 (z i) (hp i) (fun x =>
      firstTreePatchFullVector (firstTreePatchOriginalExternal S' D ζ radius c site) (⟨i,x.1⟩,x.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

/-- **Per-input lifts after the selected-matrix transformation.** The lifted
canonical source cumulant is the reference patch cumulant with translated
patches, multiplied by the canonical phases of the REFERENCE inputs. -/
theorem torusFirstStep_canonicalSourceCumulant_lift_eq_patch
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (z : Fin (r+1) → HexCoord)
    (p p' : Fin (r+1) → FirstTreeCanonicalInput)
    (hp : ∀ i, (p' i).1.1.1 = rgTranslatePlanarEdge (z i) '' (p i).1.1.1)
    (hb : ∀ i, (p' i).2 = (p i).2)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights twist (p v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p v)).2.2 D.weights).det ≠ 0) :
    let S'' := fun i => (firstTreeCanonicalInputData L M (p i)).2.2.translate (z i)
    firstTreeCanonicalSourceCumulant Q L M D twist ζ radius c site p' =
      (∏ i, firstTreeCanonicalWordPhase L M (p i)) •
        firstTreePatchCumulant S'' D
          (fun i => firstTreeCanonicalInputCoefficient Q D.weights twist (p i))
          (firstTreePatchConvolutionVector S'' D ζ radius c site) := by
  intro S''
  let e := firstTreePatchOriginalExternal S'' D ζ radius c site
  let coefficient := fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v)
  have hword (v : Fin (r + 1)) :
      coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod =
      firstTreeCanonicalWordPhase L M (p v) • (coefficient v • firstTreePatchFullInput e v) := by
    have he := firstTreeCanonicalWordPhase_spec L M (p v) _
      (fun x => firstTreePatchFullVector e (⟨v, x.1⟩, x.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      List.prod_ofFn, ← ExteriorAlgebra.ιMulti_apply] at he
    rw [he, smul_comm]
    rfl
  have hdet'' : ∀ v, coefficient v ≠ 0 → (selectedPatchMatrix (S'' v) D.weights).det ≠ 0 := by
    intro v hv
    change (selectedPatchMatrix ((firstTreeCanonicalInputData L M (p v)).2.2.translate (z v))
      D.weights).det ≠ 0
    rw [selectedPatchMatrix_translate]
    exact hdet v hv
  rw [torusFirstStep_canonicalSourceCumulant_liftReference Q L M D twist ζ radius c site z p p'
    hp hb]
  change gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S'' D)
    (fun v => coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod) = _
  simp_rw [hword]
  rw [firstTreeCovarianceCumulant_smul_inputs,
    firstTreePatchOriginalCumulant_eq S'' D ζ radius c site coefficient hdet'']

/-- The selected-patch BBF expression of a lifted bulk tuple in the slot labels
of the reference tuple `i`: the reference phases, coefficients, determinants,
words and labels, with every reference patch translated by its own shift `z j`.
At `z = 0` it is `torusFirstStepBulkPatchBBFSum` with the canonical phases. -/
@[expose] noncomputable def torusFirstStepBulkLiftedBBFSum
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (z : Fin (i.1 + 1) → HexCoord) : ℂ :=
    let P := Finset.univ.image v
    let d := firstTreeSupportWindowSize sites P
    let U := firstTreeWindowLabels sites d P
    let p := i.2
    let S := fun j => (firstTreeCanonicalInputData L M (p j)).2.2.translate (z j)
    let e := firstTreePatchConvolutionVector S D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites d)
    let words := firstTreePatchWord (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    (initialEndpoint_orderingSign v * initialEndpoint_supportSign sites P *
      (((i.1 + 1).factorial : ℂ)⁻¹) *
      (∏ j, firstTreeCanonicalWordPhase L M (p j) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p j) /
          (selectedPatchMatrix (firstTreeCanonicalInputData L M (p j)).2.2
            D.cutoff.weights).det))) *
      ∑' k, torusFirstStepBBFCoordinateEntry (firstTreePatchCovariance S D.cutoff)
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (e ∘ label) U k

/-- **Every element of the planar fibre in the reference labels.** A bulk tuple
whose inputs are the reference inputs translated by `z j` (same thin/fat labels)
is the lifted BBF expression of the reference tuple. -/
theorem torusFirstStep_bulkOrderedTuple_lift_eq_liftedBBFSum
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ j, (p' j).1.1.1 = rgTranslatePlanarEdge (z j) '' (i.2 j).1.1.1)
    (hb : ∀ j, (p' j).2 = (i.2 j).2)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (i.2 j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.cutoff.weights).det ≠ 0)
    (hphys : FirstTreePhysicalSupport (Finset.univ.image v)) :
    torusFirstStepBulkOrderedTuple Q D L M sites v ⟨i.1, p'⟩ =
      torusFirstStepBulkLiftedBBFSum Q D L M sites v i z := by
  let P := Finset.univ.image v
  let d := firstTreeSupportWindowSize sites P
  let U := firstTreeWindowLabels sites d P
  have hpatch := torusFirstStep_canonicalSourceCumulant_lift_eq_patch Q L M D.cutoff
    (fun _ => 1) D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) z i.2 p' hp hb hdet
  unfold torusFirstStepBulkOrderedTuple
  rw [initialEndpoint_signedGlobalCoefficient_eq, firstBulkZeroSourceGlobalCoefficient_eq]
  unfold firstTreeSourceGlobalCoefficient
  rw [ite_eq_left hphys]
  change initialEndpoint_orderingSign v *
    ((monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) ⟨i.1, p'⟩) *
        initialEndpoint_supportSign sites P) = _
  rw [firstTreeCanonicalSourceSeriesTerm]
  dsimp only
  rw [hpatch, map_smul, map_smul]
  unfold firstTreePatchCumulant
  rw [← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even _)),
    torusFirstStep_bbfCoordinateSum_eq_tsum]
  unfold torusFirstStepBulkLiftedBBFSum
  simp only [smul_eq_mul, Finset.prod_mul_distrib, selectedPatchMatrix_translate, P, d, U,
    Function.comp_def]
  ring

end TiltedIsing.Impl.RG
