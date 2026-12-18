-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputWindows
import TiltedIsing.Impl.RG.BulkFirstStepCanonicalTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepReindex
public import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
public import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
import Mathlib.Tactic

/-! # Translation of the moving first integration

Lemma 5.27 [`lem:moving-first-integration`]. Translate both the labelled input tuple and the physical
output sites in the original Gaussian cumulant. The translated
coefficient retains its full complex value.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The original fast covariance pulls back to exactly the old one
when the local endpoint maps implement a common physical translation. -/
theorem firstStepFamilyOriginalCovariance_reindex_translate
    {n n' t t' : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstStepFamilyData ι C) (y : ι) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z) :
    (firstStepFamilyPatchOriginalCovariance S' D y).submatrix
      (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb) =
      firstStepFamilyPatchOriginalCovariance S D y := by
  ext i j
  change D.covariance.kernel y
    (selectedPatchFourierCoord
      (-(S' (firstTreePatchEnum n' (firstBulkPatchIndexMap eb j)).1).black
        (firstTreePatchEnum n' (firstBulkPatchIndexMap eb j)).2) -
      selectedPatchFourierCoord
      (-(S' (firstTreePatchEnum n' (firstBulkPatchIndexMap ew i)).1).white
        (firstTreePatchEnum n' (firstBulkPatchIndexMap ew i)).2)) =
    D.covariance.kernel y
      (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
        (firstTreePatchEnum n j).2) -
       selectedPatchFourierCoord (-(S (firstTreePatchEnum n i).1).white
        (firstTreePatchEnum n i).2))
  rw [firstBulkPatchEnum_index,firstBulkPatchEnum_index]
  simp only [hb,hw,add_sub_add_right_eq_sub]

/-- The same occurrence maps carry the actual fast-plus-slow field
vectors to their translated versions. No bound or selected-matrix
identity is substituted for this equality of complex vectors. -/
theorem firstStepFamilyOriginalFullVector_reindex_translate
    {n n' t t' : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstStepFamilyData ι C) (y : ι) (c : ℝ)
    (site : Fin d → ℤ × ℤ) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z)
    (v : V) (x : Fin (n v) × Bool) :
    gaussianExternalGeneratorMap (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb)
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site)
        (⟨v,x.1⟩,x.2)) =
      firstTreePatchFullVector
        (firstStepFamilyPatchOriginalExternal S' D y c (fun j => site j + z))
        (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2) := by
  rcases x with ⟨i,b⟩
  cases b <;>
    simp [firstTreePatchFullVector,gaussianExternalGeneratorMap,
      firstBulkPatchIndex_slot,firstBulkPatchWordMap,firstStepFamilyPatchOriginalExternal,hb,hw]

/-- Translation and independent local reindexings preserve the actual
original-word cumulant. This includes every complex sign and every
remaining-field coefficient; no norm comparison is used. -/
theorem firstStepFamilyOriginalWordCumulant_reindex_translate
    {n n' t t' : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (ew eb : ∀ v, Fin (n v) → Fin (n' v))
    (D : FirstStepFamilyData ι C) (y : ι) (c : ℝ)
    (site : Fin d → ℤ × ℤ) (z : ℤ × ℤ)
    (hb : ∀ v i, selectedPatchFourierCoord (-(S' v).black (eb v i)) =
      selectedPatchFourierCoord (-(S v).black i) + z)
    (hw : ∀ v i, selectedPatchFourierCoord (-(S' v).white (ew v i)) =
      selectedPatchFourierCoord (-(S v).white i) + z)
    (word : ∀ v, List (Fin (n v) × Bool)) (coefficient : V → ℂ) :
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S' D y)
      (fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector
          (firstStepFamilyPatchOriginalExternal S' D y c (fun j => site j + z))
          (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2)))).prod) =
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D y)
      (fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site)
          (⟨v,x.1⟩,x.2)))).prod) := by
  let X := fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
    (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site)
      (⟨v,x.1⟩,x.2)))).prod
  have he (v : V) :
      coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector
          (firstStepFamilyPatchOriginalExternal S' D y c (fun j => site j + z))
          (⟨v,(firstBulkPatchWordMap ew eb v x).1⟩,x.2)))).prod =
      ExteriorAlgebra.map (gaussianExternalGeneratorMap
        (firstBulkPatchIndexMap ew) (firstBulkPatchIndexMap eb)) (X v) := by
    simp only [X,map_smul,map_list_prod, List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι,
      firstStepFamilyOriginalFullVector_reindex_translate S S' ew eb D y c site z hb hw]
  simp_rw [he]
  rw [firstBulkGaussianCumulant_reindex,
    firstStepFamilyOriginalCovariance_reindex_translate S S' ew eb D y z hb hw]

/-- Actual unrestricted zero-source connected coefficients are
translation covariant. The original input weights, all complex signs,
fast covariance and slow convolution are retained. Patch choices may
be changed simultaneously. -/
theorem firstStepFamilyCanonicalSourceCumulant_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (y : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord) (z : HexCoord)
    (p p' : Fin (r+1) → FirstTreeCanonicalInput)
    (hp : ∀ i, (p' i).1.1.1 = rgTranslatePlanarEdge z '' (p i).1.1.1)
    (hb : ∀ i, (p' i).2 = (p i).2) :
    firstStepFamilyCanonicalSourceCumulant Q L' T' D y twist c
      (fun i => site i + firstBulkFourierShift z) p' =
      firstStepFamilyCanonicalSourceCumulant Q L T D y twist c site p := by
  let S := fun i => (firstTreeCanonicalInputData L T (p i)).2.2
  let S' := fun i => (firstTreeCanonicalInputData L' T' (p' i)).2.2
  let hs := fun i => firstBulkCanonicalSupport_translate L L' T T'
    (p i).1 (p' i).1 (p i).2 (p' i).2 z (hp i)
  let e := fun i => firstBulkTranslatedSlotMap (S i) (S' i) (firstBulkFourierShift z) (hs i)
  let ew := fun i j => (e i (j,true)).1
  let eb := fun i j => (e i (j,false)).1
  have hc (i) : firstTreeCanonicalInputCoefficient Q D.weights twist (p' i) =
      firstTreeCanonicalInputCoefficient Q D.weights twist (p i) := by
    have he := firstBulkCanonicalCoefficient_translate Q D.weights twist
      (p i).1 (p' i).1 (p i).2 z (hp i)
    change firstTreeCanonicalInputCoefficient Q D.weights twist ((p' i).1,(p' i).2) =
      firstTreeCanonicalInputCoefficient Q D.weights twist ((p i).1,(p i).2)
    rw [hb]
    exact he
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb D y c site
    (firstBulkFourierShift z)
    (fun i => (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).1)
    (fun i => (firstBulkTranslatedSlotMap_endpoints (S i) (S' i) _ (hs i)).2)
    (fun i => firstTreeCanonicalSourceWord L T (p i))
    (fun i => firstTreeCanonicalInputCoefficient Q D.weights twist (p i))
  have hmap (i x) : firstBulkPatchWordMap ew eb i x = e i x := by
    apply Prod.ext
    · rcases x with ⟨j,b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S i) (S' i) _ (hs i) x).symm
  simp only [hmap] at he
  unfold firstStepFamilyCanonicalSourceCumulant
  dsimp only
  simp_rw [hc]
  convert he using 1
  congr 1
  funext i
  congr 1
  have hword := firstBulkCanonicalWord_prod_translate L L' T T' (p i).1 (p' i).1
    (p i).2 (p' i).2 z (hp i) (fun x =>
      firstTreePatchFullVector
        (firstStepFamilyPatchOriginalExternal S' D y c (fun j => site j + firstBulkFourierShift z))
        (⟨i,x.1⟩,x.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

/-- The exact logarithmic summand transports every repeated input and
every remaining field, including its factorial symmetry factor. -/
theorem firstStepFamilyCanonicalSeriesTerm_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    firstStepFamilyCanonicalSourceSeriesTerm Q L' T' D y twist c
      (fun j => site j + firstBulkFourierShift z) (firstBulkTupleTranslation z i) =
      firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i := by
  change (_ : ℂ) • firstStepFamilyCanonicalSourceCumulant Q L' T' D y twist c
    (fun j => site j + firstBulkFourierShift z)
    (fun v => firstBulkInputTranslation z (i.2 v)) = _
  rw [firstStepFamilyCanonicalSourceCumulant_translate Q L L' T T' D y twist c site z
    i.2 (fun v => firstBulkInputTranslation z (i.2 v))
    (fun v => firstBulkTranslatePattern_set z (i.2 v).1) (fun _ => rfl)]
  rfl

theorem firstStepFamilySourceWindowCoefficient_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ HexCoord) (n : ℕ) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    firstStepFamilySourceWindowCoefficient Q L' T' D y twist c
      (firstBulkSitesTranslation z sites) n (firstBulkTupleTranslation z i)
      (S.image (firstBulkFieldTranslation z)) =
      firstStepFamilySourceWindowCoefficient Q L T D y twist c sites n i S := by
  unfold firstStepFamilySourceWindowCoefficient
  rw [firstBulkWindowLabels_translate]
  change (monomialBasis n).coord (firstTreeWindowLabels sites n S)
    (firstStepFamilyCanonicalSourceSeriesTerm Q L' T' D y twist c
      (fun j => firstTreeWindowSite sites n j + firstBulkFourierShift z)
      (firstBulkTupleTranslation z i)) = _
  rw [firstStepFamilyCanonicalSeriesTerm_translate]

/-- Every actual complex global summand is translation covariant;
this includes nonphysical supports, whose coefficients are zero. -/
theorem firstStepFamilySourceGlobalCoefficient_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ HexCoord) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    firstStepFamilySourceGlobalCoefficient Q L' T' D y twist c
      (firstBulkSitesTranslation z sites) (firstBulkTupleTranslation z i)
      (S.image (firstBulkFieldTranslation z)) =
      firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S := by
  simp only [firstStepFamilySourceGlobalCoefficient,firstBulkPhysicalSupport_translate,
    firstBulkSupportWindowSize_translate]
  split_ifs
  · exact firstStepFamilySourceWindowCoefficient_translate Q L L' T T' D y twist c
      sites _ z i S
  · rfl

end TiltedIsing.Impl.RG
