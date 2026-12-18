-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
public import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
public import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
public import TiltedIsing.Impl.RG.BulkFirstStepPairedTranslation
public import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputRestriction
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesWindowReindex
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection
public import TiltedIsing.Impl.RG.SelectedPatchTranslate
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Tactic

/-!
# Translation of the moving first step with per-edge sources

Proof of the first-step part of the translation covariance in `thm:bulk-source-functional`
(the proof of Theorem 5.34 [`thm:bulk-source-functional`]: "Translation covariance follows from that of the original edge sources and the bulk kernels"), for the moving
first-step kernel with per-edge sources `movingFirstStepBulkKernel` (Lemma 5.27 [`lem:moving-first-integration`]).

A common translation by `z` of the input patterns, of the pure source edges and of the
output sites leaves every Gaussian connected coefficient unchanged (the moving fast covariance
and slow convolutions are translation invariant, `firstStepFamilyOriginalWordCumulant_reindex_translate`).
Output field positions are in the reflected Fourier coordinates, so the output sites move by
`firstBulkFourierShift z`, while the edges (patterns and pure sources) move by `z`.

This file proves, with no premise:

1. The combined (interaction + pure source) cumulant is translation invariant
 (`movingFirstSourceCombinedCumulant_translate`), as is its restriction to a smaller output
 window (`movingFirstSourceCombinedCumulant_restrict`);
2. The Taylor coefficient of a tuple transforms by renaming the source variables
 (`movingSourceTupleTaylor_translate`, via `MvPowerSeries.rename`);
3. The per-monomial kernel is independent of the output enumeration
 (`movingFirstStepBulkKernel_sites_independent`) and is translation covariant with the
 exterior transport sign (`movingFirstStepBulkKernel_translate`), the analogue for every
 source monomial of `movingFirstStepSignedKernel_translate`.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-! ## 1. Translation of the combined inputs -/

/-- Translation of a source edge `(x, r)` (black vertex at `x`, direction `r`) by `z`. -/
def movingSourceEdgeShift (z : HexCoord) : FirstSourceEdge ≃ FirstSourceEdge :=
  Equiv.prodCongr (Equiv.addRight z) (Equiv.refl _)

omit [LinearOrder FieldOccurrence] in
@[simp] theorem movingSourceEdgeShift_apply (z : HexCoord) (e : FirstSourceEdge) :
    movingSourceEdgeShift z e = (e.1 + z, e.2) := rfl

/-- Translation of a combined input: the pattern of an interaction vertex and the edge of a
pure source vertex are translated by `z`. -/
noncomputable def movingCombinedInputTranslation (z : HexCoord) :
    FirstSourceCombinedInput ≃ FirstSourceCombinedInput :=
  Equiv.sumCongr (firstBulkInputTranslation z) (movingSourceEdgeShift z)

/-- Translation of every repeated combined input tuple. -/
noncomputable def movingCombinedTupleTranslation (z : HexCoord) :
    FirstTreeInputTupleIndex FirstSourceCombinedInput ≃
      FirstTreeInputTupleIndex FirstSourceCombinedInput :=
  Equiv.sigmaCongrRight (fun _ => Equiv.piCongrRight (fun _ => movingCombinedInputTranslation z))

omit [LinearOrder FieldOccurrence] in
theorem firstSourceFreeSupport_shift (z : HexCoord) (e : FirstSourceEdge) :
    firstSourceFreeSupport (movingSourceEdgeShift z e) =
      (firstSourceFreeSupport e).image (translateHex z) := by
  simp [firstSourceFreeSupport, Finset.image_insert, translateHex, blackVertex, whiteVertex,
    selectedPatch_neighbor_translate]

omit [LinearOrder FieldOccurrence] in
/-- The physical vertices of a translated combined input are the translated vertices. -/
theorem movingCombinedSupport_translate (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (z : HexCoord) (q : FirstSourceCombinedInput) :
    firstTreePatchSupport (firstSourceCombinedData L T (movingCombinedInputTranslation z q)).2.2 =
      (firstTreePatchSupport (firstSourceCombinedData L T q).2.2).image
        (translateHex (firstBulkFourierShift z)) := by
  cases q with
  | inl p =>
    exact firstBulkCanonicalSupport_translate L L T T p.1 (firstBulkTranslatePattern z p.1)
      p.2 p.2 z (firstBulkTranslatePattern_set z p.1)
  | inr e =>
    change firstTreePatchSupport (firstSourceFreePatch (movingSourceEdgeShift z e)) =
      (firstTreePatchSupport (firstSourceFreePatch e)).image _
    rw [firstSourceFreePatch_support, firstSourceFreePatch_support, firstSourceFreeSupport_shift,
      Finset.image_image, Finset.image_image]
    simp only [Function.comp_def, firstBulkPatchVertex_translate]

omit [LinearOrder FieldOccurrence] in
/-- On a one-edge patch the translated slot map is the identity. -/
theorem firstBulkTranslatedSlotMap_one (S S' : SelectedPatchSupport 1 0) (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z))
    (x : Fin 1 × Bool) : firstBulkTranslatedSlotMap S S' z h x = x :=
  Prod.ext (Subsingleton.elim _ _) (firstBulkTranslatedSlotMap_color S S' z h x)

omit [LinearOrder FieldOccurrence] in
/-- The paired word `ψ_b ψ_w` of a one-edge patch is unchanged by the translated slot map. -/
theorem firstBulkTranslatedSlotMap_one_word (S S' : SelectedPatchSupport 1 0) (z : HexCoord)
    (h : firstTreePatchSupport S' = (firstTreePatchSupport S).image (translateHex z))
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (f : Fin 1 × Bool → Y) :
    (([(0,true),(0,false)] : List (Fin 1 × Bool)).map (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
      (([(0,true),(0,false)] : List (Fin 1 × Bool)).map (fun x => ExteriorAlgebra.ι ℂ
        (f (firstBulkTranslatedSlotMap S S' z h x)))).prod := by
  simp only [firstBulkTranslatedSlotMap_one]

omit [LinearOrder FieldOccurrence] in
/-- The paired word of a translated combined input, read through the translated slot map. -/
theorem movingCombinedWord_prod_translate (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (z : HexCoord) (q : FirstSourceCombinedInput)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (f : Fin (firstSourceCombinedData L T (movingCombinedInputTranslation z q)).1 × Bool → Y) :
    ((firstSourceCombinedWord L T (movingCombinedInputTranslation z q)).map
        (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
      ((firstSourceCombinedWord L T q).map (fun x => ExteriorAlgebra.ι ℂ
        (f (firstBulkTranslatedSlotMap (firstSourceCombinedData L T q).2.2
          (firstSourceCombinedData L T (movingCombinedInputTranslation z q)).2.2
          (firstBulkFourierShift z) (movingCombinedSupport_translate L T z q) x)))).prod := by
  cases q with
  | inl p =>
    exact firstBulkCanonicalWord_prod_translate L L T T p.1 (firstBulkTranslatePattern z p.1)
      p.2 p.2 z (firstBulkTranslatePattern_set z p.1) f
  | inr e =>
    exact firstBulkTranslatedSlotMap_one_word (firstSourceFreePatch e)
      (firstSourceFreePatch (movingSourceEdgeShift z e)) (firstBulkFourierShift z)
      (movingCombinedSupport_translate L T z (Sum.inr e)) f

omit [LinearOrder FieldOccurrence] in
/-- **The moving combined cumulant is translation invariant**: translating every input
(patterns and pure source edges by `z`) and the output sites (by `firstBulkFourierShift z`)
leaves the connected coefficient, with all its signs, unchanged. -/
theorem movingFirstSourceCombinedCumulant_translate (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (K : FirstStepFamilyData ι C) (y : ι) (c : ℝ) {d r : ℕ} (site : Fin d → HexCoord)
    (z : HexCoord) (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    movingFirstSourceCombinedCumulant L T K y c (fun i => site i + firstBulkFourierShift z)
        (fun v => movingCombinedInputTranslation z (p v)) coefficient =
      movingFirstSourceCombinedCumulant L T K y c site p coefficient := by
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let S' := fun v => (firstSourceCombinedData L T (movingCombinedInputTranslation z (p v))).2.2
  let hs := fun v => movingCombinedSupport_translate L T z (p v)
  let e := fun v => firstBulkTranslatedSlotMap (S v) (S' v) (firstBulkFourierShift z) (hs v)
  let ew := fun v j => (e v (j,true)).1
  let eb := fun v j => (e v (j,false)).1
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb K y c site
    (firstBulkFourierShift z)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).1)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).2)
    (fun v => firstSourceCombinedWord L T (p v)) coefficient
  have hmap (v x) : firstBulkPatchWordMap ew eb v x = e v x := by
    apply Prod.ext
    · rcases x with ⟨j,b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S v) (S' v) _ (hs v) x).symm
  simp only [hmap] at he
  unfold movingFirstSourceCombinedCumulant
  dsimp only
  convert he using 1
  congr 1
  funext v
  congr 1
  have hword := movingCombinedWord_prod_translate L T z (p v) (fun x =>
    firstTreePatchFullVector
      (firstStepFamilyPatchOriginalExternal S' K y c (fun j => site j + firstBulkFourierShift z))
      (⟨v,x.1⟩,x.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

omit [LinearOrder FieldOccurrence] in
/-- The unit-coefficient summand is translation invariant. -/
theorem movingFirstSourceUnitTerm_translate (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (K : FirstStepFamilyData ι C) (y : ι) {d : ℕ} (site : Fin d → HexCoord) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingFirstSourceUnitTerm L T K y (fun j => site j + firstBulkFourierShift z)
        (movingCombinedTupleTranslation z i) =
      movingFirstSourceUnitTerm L T K y site i := by
  unfold movingFirstSourceUnitTerm
  exact congrArg _ (movingFirstSourceCombinedCumulant_translate L T K y 1 site z i.2 1)

/-! ## 2. Output restriction and independence of the output enumeration -/

omit [LinearOrder FieldOccurrence] in
theorem movingPatchOriginalExternal_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeOutputRestriction f (firstStepFamilyPatchOriginalExternal S D y c site x) =
      firstStepFamilyPatchOriginalExternal S D y c (site ∘ f) x := by
  unfold firstStepFamilyPatchOriginalExternal
  split_ifs <;> rw [firstTreeOutputRestriction_twoColour] <;> rfl

omit [LinearOrder FieldOccurrence] in
theorem movingPatchFullVector_restrict
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d e : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (x : FirstTreePatchLabel n) :
    firstTreeExternalGeneratorMap (firstTreeOutputRestriction f)
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c site) x) =
      firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S D y c (site ∘ f)) x := by
  apply Prod.ext
  · rfl
  · exact movingPatchOriginalExternal_restrict S D y c site f x

omit [LinearOrder FieldOccurrence] in
/-- Restriction of the output window commutes with the combined cumulant. -/
theorem movingFirstSourceCombinedCumulant_restrict (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (K : FirstStepFamilyData ι C) (y : ι) (c : ℝ) {d e r : ℕ} (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (p : Fin (r+1) → FirstSourceCombinedInput)
    (coefficient : Fin (r+1) → ℂ) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (movingFirstSourceCombinedCumulant L T K y c site p coefficient) =
      movingFirstSourceCombinedCumulant L T K y c (site ∘ f) p coefficient := by
  unfold movingFirstSourceCombinedCumulant
  rw [← firstTreeExternalCumulant_naturality]
  congr 1
  funext v
  rw [map_smul, map_list_prod, List.map_map]
  congr 1
  apply congrArg List.prod
  apply congrArg (fun g => List.map g (firstSourceCombinedWord L T (p v)))
  funext x
  simp only [Function.comp_apply]
  rw [ExteriorAlgebra.map_apply_ι]
  exact congrArg (ExteriorAlgebra.ι ℂ) (movingPatchFullVector_restrict _ K y c site f _)

omit [LinearOrder FieldOccurrence] in
theorem movingFirstSourceUnitTerm_restrict (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (K : FirstStepFamilyData ι C) (y : ι) {d e : ℕ} (site : Fin e → ℤ × ℤ)
    (f : Fin d → Fin e) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f) (movingFirstSourceUnitTerm L T K y site i) =
      movingFirstSourceUnitTerm L T K y (site ∘ f) i := by
  simp only [movingFirstSourceUnitTerm, map_smul, movingFirstSourceCombinedCumulant_restrict]

/-- The unit-coefficient summand of a combined tuple in the physical occurrence basis. -/
noncomputable def movingSourceUnitSignedWindowCoefficient (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (y : ι)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_exteriorBasis.repr
    (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
      (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)) S

theorem movingSourceUnitSignedWindowCoefficient_include (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (y : ι)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hf : Function.Injective f) (hsite : ∀ i, sites' (f i).val = sites i.val)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d) :
    movingSourceUnitSignedWindowCoefficient L T K y sites d i S =
      movingSourceUnitSignedWindowCoefficient L T K y sites' e i S := by
  have he : firstTreeWindowSite sites' e ∘ f = firstTreeWindowSite sites d := by
    funext j
    exact hsite j
  unfold movingSourceUnitSignedWindowCoefficient
  rw [← he, ← movingFirstSourceUnitTerm_restrict,
    initialEndpoint_windowInteraction_restrict sites sites' f hf hsite,
    initialEndpoint_supportProjection_coordinate _ S hS]

/-- Any two finite windows containing the support give the same signed coefficient. -/
theorem movingSourceUnitSignedWindowCoefficient_independent (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (y : ι)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) (d d' : ℕ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d) (hS' : S ⊆ firstTreeWindowSupport sites' d') :
    movingSourceUnitSignedWindowCoefficient L T K y sites d i S =
      movingSourceUnitSignedWindowCoefficient L T K y sites' d' i S := by
  let e := max (Finset.univ.sup (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
  let f : Fin d → Fin e := fun j => ⟨sites'.symm (sites j.val), by
    have h := Finset.le_sup (f := fun j : Fin d => sites'.symm (sites j.val) + 1)
      (Finset.mem_univ j)
    have he := le_max_left (Finset.univ.sup
      (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
    dsimp only [e]
    omega⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Fin.ext
    exact sites.injective (sites'.symm.injective (congrArg Fin.val hjk))
  have he' : d' ≤ e := le_max_right _ _
  exact (movingSourceUnitSignedWindowCoefficient_include L T K y
    sites sites' f hf (fun j => sites'.apply_symm_apply _) i S hS).trans
    (movingSourceUnitSignedWindowCoefficient_include L T K y
      sites' sites' (Fin.castLE he') (Fin.castLE_injective he') (fun _ => rfl) i S hS').symm

/-- At a nonzero monomial and a physical support, the kernel is the sum over tuples of the
Taylor coefficient times the signed unit coefficient. -/
theorem movingFirstStepBulkKernel_eq_signed
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence)
    (m : CoefficientRgFirstStepPlanarMultiIndex) (hm : m ≠ 0) (hS : FirstTreePhysicalSupport S) :
    movingFirstStepBulkKernel Q K L T sites y S m =
      ∑' i, movingSourceTupleTaylor Q K.weights m i *
        movingSourceUnitSignedWindowCoefficient L T K y sites
          (firstTreeSupportWindowSize sites S) i S := by
  simp only [movingFirstStepBulkKernel, hm, hS, ↓reduceIte]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold movingSourceUnitSignedWindowCoefficient
  have him := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
    (firstTreePhysicalSupport_subset_window sites S hS)
  have he := initialEndpoint_windowInteraction_coordinate sites
    (firstTreeSupportWindowSize sites S)
    (movingFirstSourceUnitTerm L T K y
      (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
    (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
  rw [him] at he
  rw [he]
  unfold initialEndpoint_supportSign
  change _ * (_ * (monomialBasis _).repr _ _) = _
  ring

/-- **The per-monomial moving kernel does not depend on the output enumeration.** -/
theorem movingFirstStepBulkKernel_sites_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) (y : ι) :
    movingFirstStepBulkKernel Q K L T sites y = movingFirstStepBulkKernel Q K L T sites' y := by
  funext S m
  by_cases hm : m = 0
  · subst hm
    simp only [movingFirstStepBulkKernel_zero_index]
    rw [movingFirstStepSignedKernel_independent Q L T K y 1 sites sites']
  · by_cases hS : FirstTreePhysicalSupport S
    · rw [movingFirstStepBulkKernel_eq_signed Q K L T sites y S m hm hS,
        movingFirstStepBulkKernel_eq_signed Q K L T sites' y S m hm hS]
      exact tsum_congr fun i => congrArg _
        (movingSourceUnitSignedWindowCoefficient_independent L T K y sites sites' _ _ i S
          (firstTreePhysicalSupport_subset_window sites S hS)
          (firstTreePhysicalSupport_subset_window sites' S hS))
    · simp [movingFirstStepBulkKernel, hm, hS]

/-! ## 3. Translation of the source Taylor coefficients -/

/-- The translation of a source multi-index: `(shift m)(e + z) = m(e)`. -/
noncomputable def movingMultiIndexShift (z : HexCoord) :
    CoefficientRgFirstStepPlanarMultiIndex ≃ CoefficientRgFirstStepPlanarMultiIndex :=
  (Finsupp.domCongr (movingSourceEdgeShift z)).toEquiv

omit [LinearOrder FieldOccurrence] in
theorem movingMultiIndexShift_apply (z : HexCoord) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    movingMultiIndexShift z m = Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding m := by
  change Finsupp.domCongr (movingSourceEdgeShift z) m = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.embDomain_eq_mapDomain]
  rfl

omit [LinearOrder FieldOccurrence] in
@[simp] theorem movingMultiIndexShift_eq_zero (z : HexCoord)
    (m : CoefficientRgFirstStepPlanarMultiIndex) : movingMultiIndexShift z m = 0 ↔ m = 0 := by
  change Finsupp.domCongr (movingSourceEdgeShift z) m = 0 ↔ m = 0
  exact EmbeddingLike.map_eq_zero_iff

omit [LinearOrder FieldOccurrence] in
theorem movingSourceExpSeries_rename (z : HexCoord) (a : FirstSourceEdge) :
    MvPowerSeries.rename (movingSourceEdgeShift z).toEmbedding (movingSourceExpSeries a) =
      (movingSourceExpSeries (movingSourceEdgeShift z a) : MvPowerSeries FirstSourceEdge ℂ) := by
  ext x
  obtain ⟨x', rfl⟩ : ∃ x', Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x' = x := by
    refine ⟨movingMultiIndexShift (-z) x, ?_⟩
    rw [← movingMultiIndexShift_apply, ← Equiv.trans_apply]
    have h : (movingMultiIndexShift (-z)).trans (movingMultiIndexShift z) = Equiv.refl _ := by
      ext m e
      simp only [movingMultiIndexShift, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
        AddEquiv.coe_toEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        Equiv.refl_apply]
      congr 1
      apply Prod.ext <;> simp [movingSourceEdgeShift]
    rw [h, Equiv.refl_apply]
  rw [MvPowerSeries.coeff_embDomain_rename]
  change (if x' = Finsupp.single a (x' a) then (((x' a).factorial : ℂ))⁻¹ else 0) =
    (if Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x' =
        Finsupp.single (movingSourceEdgeShift z a)
          (Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x'
            (movingSourceEdgeShift z a)) then
      (((Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x'
        (movingSourceEdgeShift z a)).factorial : ℂ))⁻¹ else 0)
  have happ : Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x'
      (movingSourceEdgeShift z a) = x' a :=
    Finsupp.embDomain_apply_self (movingSourceEdgeShift z).toEmbedding x' a
  have hiff : Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding x' =
      Finsupp.single (movingSourceEdgeShift z a) (x' a) ↔ x' = Finsupp.single a (x' a) := by
    rw [show Finsupp.single (movingSourceEdgeShift z a) (x' a) =
      Finsupp.embDomain (movingSourceEdgeShift z).toEmbedding (Finsupp.single a (x' a)) by
        rw [Finsupp.embDomain_single]; rfl]
    exact (Finsupp.embDomain_injective _).eq_iff
  rw [happ]
  simp only [hiff]

omit [LinearOrder FieldOccurrence] in
theorem torusFirstStepSourceEdge_shift (z : HexCoord) (e : FirstSourceEdge) :
    torusFirstStepSourceEdge (movingSourceEdgeShift z e) =
      rgTranslatePlanarEdge z (torusFirstStepSourceEdge e) := by
  simp [torusFirstStepSourceEdge, rgTranslatePlanarEdge, translateHex, blackVertex, whiteVertex,
    selectedPatch_neighbor_translate]

omit [LinearOrder FieldOccurrence] in
/-- The source variables of a translated pattern are the translated source variables. -/
theorem movingSourcePatternEdges_translate (z : HexCoord) (P : RGPlanarPattern) :
    movingSourcePatternEdges (firstBulkTranslatePattern z P) =
      (movingSourcePatternEdges P).map (movingSourceEdgeShift z).toEmbedding := by
  ext e
  simp only [movingSourcePatternEdges, Finset.mem_preimage, Finset.mem_map,
    Equiv.coe_toEmbedding]
  rw [firstBulkPlanarEdges_translate P _ z (firstBulkTranslatePattern_set z P)]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hfe⟩
    refine ⟨movingSourceEdgeShift (-z) e, ?_, ?_⟩
    · have h : rgTranslatePlanarEdge z (torusFirstStepSourceEdge (movingSourceEdgeShift (-z) e)) =
          rgTranslatePlanarEdge z f := by
        rw [← torusFirstStepSourceEdge_shift, hfe]
        congr 1
        simp
      rw [firstBulkTranslatePlanarEdge_injective z h]
      exact hf
    · simp
  · rintro ⟨e', he', rfl⟩
    exact ⟨_, he', (torusFirstStepSourceEdge_shift z e').symm⟩

omit [LinearOrder FieldOccurrence] in
theorem rgPlanarBerezinEdgeCoefficient_sourceShift (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (z : HexCoord) (e : FirstSourceEdge) :
    rgPlanarBerezinEdgeCoefficient w twist (torusFirstStepSourceEdge (movingSourceEdgeShift z e)) =
      rgPlanarBerezinEdgeCoefficient w twist (torusFirstStepSourceEdge e) := by
  rw [torusFirstStepSourceEdge_shift]
  unfold rgPlanarBerezinEdgeCoefficient rgTranslatePlanarEdge
  rw [edgeOrientation_translateSurfaceEdge]

omit [LinearOrder FieldOccurrence] in
/-- The source series of a translated combined input is the renamed source series. -/
theorem movingSourceVertexSeries_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (z : HexCoord) (q : FirstSourceCombinedInput) :
    movingSourceVertexSeries Q w (movingCombinedInputTranslation z q) =
      MvPowerSeries.rename (movingSourceEdgeShift z).toEmbedding
        (movingSourceVertexSeries Q w q) := by
  cases q with
  | inl p =>
    change MvPowerSeries.C (firstTreeCanonicalInputCoefficient Q w (fun _ => 1)
        (firstBulkTranslatePattern z p.1, p.2)) *
        ∏ e ∈ movingSourcePatternEdges (firstBulkTranslatePattern z p.1), movingSourceExpSeries e =
      MvPowerSeries.rename (movingSourceEdgeShift z).toEmbedding
        (MvPowerSeries.C (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p) *
          ∏ e ∈ movingSourcePatternEdges p.1, movingSourceExpSeries e)
    rw [firstBulkCanonicalCoefficient_translate Q w (fun _ => 1) p.1
      (firstBulkTranslatePattern z p.1) p.2 z (firstBulkTranslatePattern_set z p.1),
      movingSourcePatternEdges_translate, Finset.prod_map, map_mul, map_prod,
      MvPowerSeries.rename_C]
    simp only [movingSourceExpSeries_rename]
    rfl
  | inr e =>
    change MvPowerSeries.C (rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
        (torusFirstStepSourceEdge (movingSourceEdgeShift z e))) *
        (movingSourceExpSeries (movingSourceEdgeShift z e) - 1) =
      MvPowerSeries.rename (movingSourceEdgeShift z).toEmbedding
        (MvPowerSeries.C (rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
          (torusFirstStepSourceEdge e)) * (movingSourceExpSeries e - 1))
    rw [rgPlanarBerezinEdgeCoefficient_sourceShift, map_mul, map_sub, map_one,
      MvPowerSeries.rename_C, movingSourceExpSeries_rename]

omit [LinearOrder FieldOccurrence] in
/-- **The Taylor coefficient of a translated tuple at the translated multi-index.** -/
theorem movingSourceTupleTaylor_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (z : HexCoord) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingSourceTupleTaylor Q w (movingMultiIndexShift z m) (movingCombinedTupleTranslation z i) =
      movingSourceTupleTaylor Q w m i := by
  unfold movingSourceTupleTaylor
  change MvPowerSeries.coeff (movingMultiIndexShift z m)
      (∏ v, movingSourceVertexSeries Q w (movingCombinedInputTranslation z (i.2 v))) = _
  simp only [movingSourceVertexSeries_translate]
  rw [← map_prod, movingMultiIndexShift_apply, MvPowerSeries.coeff_embDomain_rename]

/-! ## 4. Translation of the per-monomial kernel -/

/-- **Translation covariance of the moving per-monomial kernel**: translating the support by
the Fourier shift of `z` and the multi-index by `z` multiplies the coefficient by the exterior
transport sign (the analogue at every source monomial of `movingFirstStepSignedKernel_translate`). -/
theorem movingFirstStepBulkKernel_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (z : HexCoord) (S : Finset FieldOccurrence)
    (hS : FirstTreePhysicalSupport S) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    movingFirstStepBulkKernel Q K L T sites y (S.image (firstBulkFieldTranslation z))
        (movingMultiIndexShift z m) =
      movingFirstStepBulkKernel Q K L T sites y S m *
        initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  by_cases hm : m = 0
  · subst hm
    rw [show movingMultiIndexShift z 0 = 0 from (movingMultiIndexShift_eq_zero z 0).2 rfl]
    simp only [movingFirstStepBulkKernel_zero_index]
    exact movingFirstStepSignedKernel_translate Q L T K y 1 sites z S hS
  · have hm' : movingMultiIndexShift z m ≠ 0 := fun h => hm ((movingMultiIndexShift_eq_zero z m).1 h)
    conv_lhs => rw [movingFirstStepBulkKernel_sites_independent Q K L T sites
      (firstBulkSitesTranslation z sites) y]
    have hp := (firstBulkPhysicalSupport_translate z S).2 hS
    simp only [movingFirstStepBulkKernel, hm, hm', hS, hp, ite_false, ite_true,
      firstBulkWindowLabels_translate, initialEndpoint_supportSign_translate sites z S hS]
    rw [← (movingCombinedTupleTranslation z).tsum_eq]
    have he : (∑' i, movingSourceTupleTaylor Q K.weights (movingMultiIndexShift z m)
        (movingCombinedTupleTranslation z i) *
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
          (movingFirstSourceUnitTerm L T K y
            (firstTreeWindowSite (firstBulkSitesTranslation z sites)
              (firstTreeSupportWindowSize sites S)) (movingCombinedTupleTranslation z i))) =
      ∑' i, movingSourceTupleTaylor Q K.weights m i *
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
          (movingFirstSourceUnitTerm L T K y
            (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i) := by
      apply tsum_congr
      intro i
      rw [movingSourceTupleTaylor_translate]
      exact congrArg _ (congrArg _ (movingFirstSourceUnitTerm_translate L T K y
        (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) z i))
    rw [firstBulkSupportWindowSize_translate, he]
    ring

end TiltedIsing.Impl.RG

