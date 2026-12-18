-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
public import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence

import Mathlib.Tactic

/-!
# The moving source cumulants do not depend on the packing witnesses

The cumulant and source coefficients of the
moving first step are intrinsic, i.e. independent of the auxiliary packing data
`L : ℕ+`, `T : PlaneHoneycombMatching` used to anchor the selected patches of the
fat inputs. The source objects (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Lemma 5.27 [`lem:moving-first-integration`]) are Gaussian
connected coefficients of the ORIGINAL physical fields; the anchoring only
enumerates the rows and columns of each complete vertex.

The proof is a relabelling. For two packings, the selected supports of one input
have the same physical support (`firstSourceCombinedPattern_support`), so each
row/column label of the first packing has a label of the second at the same
physical vertex (`firstTreeOriginalSlotPosition`), and the paired-edge words
correspond under this map (both list the physical vertices in the order of
`firstTreePlanarSourceWord`). The black and white generators are relabelled
INDEPENDENTLY (the two packings may pair rows and columns differently); the
Gaussian cumulant is natural under such maps
(`gaussianCovarianceJointCumulant_naturality`), and the original fast covariance
and slow convolutions depend on the physical positions only.

Main results (all PROVEN, no premise):
* `firstStepFamilyOriginalCumulant_transport` (general relabelling);
* `firstStepFamilySourceCombinedCumulant_packing_independent`;
* `firstStepFamilyCanonicalSourceCumulant_packing_independent`;
* the moving objects of `CoefficientRgMovingSourceKernel`:
  `movingFirstSourceCombinedCumulant_packing_independent`,
  `movingFirstStepSignedBulkAt_packing_independent`,
  `movingFirstStepSignedSourcePartAt_packing_independent`,
  `movingFirstStepBulkKernel_packing_independent`,
  `movingFirstStepSignedKernel_packing_independent`.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-! ## Slot positions -/

theorem firstTreeOriginalSlotPosition_snd {n t : ℕ} (S : SelectedPatchSupport n t)
    (x : Fin n × Bool) : (firstTreeOriginalSlotPosition S x).2 = !x.2 := by
  unfold firstTreeOriginalSlotPosition
  cases x.2 <;> rfl

theorem firstTreeOriginalSlotPosition_true {n t : ℕ} (S : SelectedPatchSupport n t)
    (k : Fin n) : firstTreeOriginalSlotPosition S (k, true) =
      (selectedPatchFourierCoord (-S.white k), false) := rfl

theorem firstTreeOriginalSlotPosition_false {n t : ℕ} (S : SelectedPatchSupport n t)
    (k : Fin n) : firstTreeOriginalSlotPosition S (k, false) =
      (selectedPatchFourierCoord (-S.black k), true) := rfl

/-- A slot map preserving physical positions preserves the colour flag. -/
theorem firstTreeSlotMap_snd {n t n' t' : ℕ} {S : SelectedPatchSupport n t}
    {S' : SelectedPatchSupport n' t'} {f : Fin n × Bool → Fin n' × Bool}
    (hf : ∀ x, firstTreeOriginalSlotPosition S' (f x) = firstTreeOriginalSlotPosition S x)
    (x : Fin n × Bool) : (f x).2 = x.2 := by
  have h := congrArg Prod.snd (hf x)
  rw [firstTreeOriginalSlotPosition_snd, firstTreeOriginalSlotPosition_snd] at h
  simpa using h

theorem firstTreeSlotMap_white {n t n' t' : ℕ} {S : SelectedPatchSupport n t}
    {S' : SelectedPatchSupport n' t'} {f : Fin n × Bool → Fin n' × Bool}
    (hf : ∀ x, firstTreeOriginalSlotPosition S' (f x) = firstTreeOriginalSlotPosition S x)
    (k : Fin n) :
    selectedPatchFourierCoord (-S'.white (f (k, true)).1) =
      selectedPatchFourierCoord (-S.white k) := by
  have hb := firstTreeSlotMap_snd hf (k, true)
  have h := hf (k, true)
  have he : f (k, true) = ((f (k, true)).1, true) := Prod.ext rfl hb
  rw [he, firstTreeOriginalSlotPosition_true, firstTreeOriginalSlotPosition_true] at h
  exact congrArg Prod.fst h

theorem firstTreeSlotMap_black {n t n' t' : ℕ} {S : SelectedPatchSupport n t}
    {S' : SelectedPatchSupport n' t'} {f : Fin n × Bool → Fin n' × Bool}
    (hf : ∀ x, firstTreeOriginalSlotPosition S' (f x) = firstTreeOriginalSlotPosition S x)
    (k : Fin n) :
    selectedPatchFourierCoord (-S'.black (f (k, false)).1) =
      selectedPatchFourierCoord (-S.black k) := by
  have hb := firstTreeSlotMap_snd hf (k, false)
  have h := hf (k, false)
  have he : f (k, false) = ((f (k, false)).1, false) := Prod.ext rfl hb
  rw [he, firstTreeOriginalSlotPosition_false, firstTreeOriginalSlotPosition_false] at h
  exact congrArg Prod.fst h

/-! ## The general relabelling -/

section Transport

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The relabelling of the black generators (rows, at the white physical
vertices) induced by a position-preserving slot map. -/
noncomputable def firstTreeSlotBlackMap {n n' : V → ℕ}
    (f : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool)
    (i : Fin (Fintype.card (Σ v : V, Fin (n v)))) :
    Fin (Fintype.card (Σ v : V, Fin (n' v))) :=
  (firstTreePatchEnum n').symm
    ⟨(firstTreePatchEnum n i).1, (f _ ((firstTreePatchEnum n i).2, true)).1⟩

/-- The relabelling of the white generators (columns, at the black physical
vertices). -/
noncomputable def firstTreeSlotWhiteMap {n n' : V → ℕ}
    (f : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool)
    (i : Fin (Fintype.card (Σ v : V, Fin (n v)))) :
    Fin (Fintype.card (Σ v : V, Fin (n' v))) :=
  (firstTreePatchEnum n').symm
    ⟨(firstTreePatchEnum n i).1, (f _ ((firstTreePatchEnum n i).2, false)).1⟩

omit [LinearOrder V] in
theorem firstTreeSlotBlackMap_symm {n n' : V → ℕ}
    (f : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool) (v : V) (k : Fin (n v)) :
    firstTreeSlotBlackMap f ((firstTreePatchEnum n).symm ⟨v, k⟩) =
      (firstTreePatchEnum n').symm ⟨v, (f v (k, true)).1⟩ := by
  unfold firstTreeSlotBlackMap
  rw [Equiv.apply_symm_apply]

omit [LinearOrder V] in
theorem firstTreeSlotWhiteMap_symm {n n' : V → ℕ}
    (f : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool) (v : V) (k : Fin (n v)) :
    firstTreeSlotWhiteMap f ((firstTreePatchEnum n).symm ⟨v, k⟩) =
      (firstTreePatchEnum n').symm ⟨v, (f v (k, false)).1⟩ := by
  unfold firstTreeSlotWhiteMap
  rw [Equiv.apply_symm_apply]

/-- **Relabelling invariance of the original Gaussian cumulant** (PROVEN). Two
families of selected supports with a position-preserving slot map between them,
and paired words that correspond under it, give the same connected coefficient
of the original fast covariance and slow convolutions. The slot map need not be
injective, and black and white generators are relabelled independently. -/
theorem firstStepFamilyOriginalCumulant_transport {n t n' t' : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (f : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool)
    (hf : ∀ v x, firstTreeOriginalSlotPosition (S' v) (f v x) =
      firstTreeOriginalSlotPosition (S v) x)
    (word : ∀ v, List (Fin (n v) × Bool)) (word' : ∀ v, List (Fin (n' v) × Bool))
    (hword : ∀ v, word' v = (word v).map (f v))
    (K : FirstStepFamilyData ι C) (member : ι) (c : ℝ) (site : Fin d → ℤ × ℤ)
    (coefficient : V → ℂ) :
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S' K member)
      (fun v => coefficient v • ((word' v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S' K member c site)
          (⟨v, x.1⟩, x.2)))).prod) =
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S K member)
      (fun v => coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S K member c site)
          (⟨v, x.1⟩, x.2)))).prod) := by
  set b := firstTreeSlotBlackMap f
  set w := firstTreeSlotWhiteMap f
  -- the generators correspond
  have hvec : ∀ v (x : Fin (n v) × Bool),
      gaussianExternalGeneratorMap b w
        (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S K member c site)
          (⟨v, x.1⟩, x.2)) =
      firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S' K member c site)
        (⟨v, (f v x).1⟩, (f v x).2) := by
    intro v x
    obtain ⟨k, β⟩ := x
    have hb := firstTreeSlotMap_snd (hf v) (k, β)
    simp only at hb
    cases β
    · have hw := firstTreeSlotMap_black (hf v) k
      simp only [firstTreePatchFullVector, hb, Bool.false_eq_true, ↓reduceIte,
        gaussianExternalGeneratorMap, LinearMap.prodMap_apply, LinearMap.id_apply,
        gaussianGeneratorMap_white, firstStepFamilyPatchOriginalExternal]
      refine Prod.ext ?_ ?_
      · simp only [w, firstTreeSlotWhiteMap_symm]
      · simp only [hw]
    · have hw := firstTreeSlotMap_white (hf v) k
      simp only [firstTreePatchFullVector, hb, ↓reduceIte,
        gaussianExternalGeneratorMap, LinearMap.prodMap_apply, LinearMap.id_apply,
        gaussianGeneratorMap_black, firstStepFamilyPatchOriginalExternal]
      refine Prod.ext ?_ ?_
      · simp only [b, firstTreeSlotBlackMap_symm]
      · simp only [hw]
  have hX : (fun v => coefficient v • ((word' v).map (fun x => ExteriorAlgebra.ι ℂ
        (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S' K member c site)
          (⟨v, x.1⟩, x.2)))).prod) =
      fun v => ExteriorAlgebra.map (gaussianExternalGeneratorMap b w)
        (coefficient v • ((word v).map (fun x => ExteriorAlgebra.ι ℂ
          (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S K member c site)
            (⟨v, x.1⟩, x.2)))).prod) := by
    funext v
    rw [map_smul, map_list_prod, List.map_map, hword v, List.map_map]
    congr 2
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, ExteriorAlgebra.map_apply_ι, hvec]
  rw [hX, gaussianCovarianceJointCumulant_naturality]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, firstStepFamilyPatchOriginalCovariance, firstTreePatchRows,
    firstTreePatchWhitePosition, b, w, firstTreeSlotBlackMap, firstTreeSlotWhiteMap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, firstTreeSlotMap_black (hf _),
    firstTreeSlotMap_white (hf _)]

end Transport

/-! ## The slot map between two packings -/

/-- The slot of the second support at the physical position of a slot of the
first, for two selected supports with the same physical support. -/
noncomputable def firstTreeSlotTransport {n t n' t' : ℕ} (S : SelectedPatchSupport n t)
    (S' : SelectedPatchSupport n' t')
    (h : firstTreePatchSupport S = firstTreePatchSupport S') (x : Fin n × Bool) :
    Fin n' × Bool :=
  (firstTreeOriginalSlotEquiv S').symm
    ⟨firstTreeOriginalSlotPosition S x, h ▸ firstTreeOriginalSlotPosition_mem S x⟩

theorem firstTreeSlotTransport_position {n t n' t' : ℕ} (S : SelectedPatchSupport n t)
    (S' : SelectedPatchSupport n' t')
    (h : firstTreePatchSupport S = firstTreePatchSupport S') (x : Fin n × Bool) :
    firstTreeOriginalSlotPosition S' (firstTreeSlotTransport S S' h x) =
      firstTreeOriginalSlotPosition S x := by
  have he := (firstTreeOriginalSlotEquiv S').apply_symm_apply
    ⟨firstTreeOriginalSlotPosition S x, h ▸ firstTreeOriginalSlotPosition_mem S x⟩
  exact congrArg Subtype.val he

/-- The transport of a slot given by its physical position. -/
theorem firstTreeSlotTransport_symm_apply {n t n' t' : ℕ} (S : SelectedPatchSupport n t)
    (S' : SelectedPatchSupport n' t')
    (h : firstTreePatchSupport S = firstTreePatchSupport S') (z : HexVertex)
    (hz : z ∈ firstTreePatchSupport S) (hz' : z ∈ firstTreePatchSupport S') :
    firstTreeSlotTransport S S' h ((firstTreeOriginalSlotEquiv S).symm ⟨z, hz⟩) =
      (firstTreeOriginalSlotEquiv S').symm ⟨z, hz'⟩ := by
  have h1 : firstTreeOriginalSlotPosition S ((firstTreeOriginalSlotEquiv S).symm ⟨z, hz⟩) = z :=
    congrArg Subtype.val ((firstTreeOriginalSlotEquiv S).apply_symm_apply ⟨z, hz⟩)
  unfold firstTreeSlotTransport
  congr 1
  exact Subtype.ext h1

theorem firstTreeSlotTransport_self {n t : ℕ} (S : SelectedPatchSupport n t)
    (x : Fin n × Bool) : firstTreeSlotTransport S S rfl x = x := by
  unfold firstTreeSlotTransport
  exact (firstTreeOriginalSlotEquiv S).symm_apply_apply x

/-- The physical supports of one combined input under two packings agree. -/
theorem firstSourceCombinedData_support_eq (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    firstTreePatchSupport (firstSourceCombinedData L T p).2.2 =
      firstTreePatchSupport (firstSourceCombinedData L' T' p).2.2 := by
  rw [firstSourceCombinedPattern_support, firstSourceCombinedPattern_support]

theorem firstTreeCanonicalInputData_support_eq (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) :
    firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 =
      firstTreePatchSupport (firstTreeCanonicalInputData L' T' p).2.2 := by
  rw [firstTreeCanonicalInputData_support, firstTreeCanonicalInputData_support]

/-- The canonical paired-edge words of two packings correspond under the slot
transport. -/
theorem firstTreeCanonicalSourceWord_transport (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) :
    firstTreeCanonicalSourceWord L' T' p = (firstTreeCanonicalSourceWord L T p).map
      (firstTreeSlotTransport _ _ (firstTreeCanonicalInputData_support_eq L L' T T' p)) := by
  unfold firstTreeCanonicalSourceWord
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [firstTreeSlotTransport_symm_apply]

/-- The combined paired-edge words of two packings correspond under the slot
transport. -/
theorem firstSourceCombinedWord_transport (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    firstSourceCombinedWord L' T' p = (firstSourceCombinedWord L T p).map
      (firstTreeSlotTransport _ _ (firstSourceCombinedData_support_eq L L' T T' p)) := by
  cases p with
  | inl q => exact firstTreeCanonicalSourceWord_transport L L' T T' q
  | inr e =>
      change ([(0,true),(0,false)] : List (Fin 1 × Bool)) =
        ([(0,true),(0,false)] : List (Fin 1 × Bool)).map
          (firstTreeSlotTransport (firstSourceFreePatch e) (firstSourceFreePatch e) _)
      simp only [List.map_cons, List.map_nil, firstTreeSlotTransport_self]

/-! ## Independence of the packing -/

/-- **The combined source cumulant does not depend on the packing** (PROVEN). -/
theorem firstStepFamilySourceCombinedCumulant_packing_independent
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    firstStepFamilySourceCombinedCumulant L' T' K member c site p coefficient =
      firstStepFamilySourceCombinedCumulant L T K member c site p coefficient := by
  unfold firstStepFamilySourceCombinedCumulant
  exact firstStepFamilyOriginalCumulant_transport
    (fun v => (firstSourceCombinedData L T (p v)).2.2)
    (fun v => (firstSourceCombinedData L' T' (p v)).2.2)
    (fun v => firstTreeSlotTransport _ _ (firstSourceCombinedData_support_eq L L' T T' (p v)))
    (fun v x => firstTreeSlotTransport_position _ _ _ x)
    (fun v => firstSourceCombinedWord L T (p v)) (fun v => firstSourceCombinedWord L' T' (p v))
    (fun v => firstSourceCombinedWord_transport L L' T T' (p v)) K member c site coefficient

/-- **The canonical source cumulant does not depend on the packing** (PROVEN). -/
theorem firstStepFamilyCanonicalSourceCumulant_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (twist : Fin 3 → ℂ) (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    firstStepFamilyCanonicalSourceCumulant Q L' T' K member twist c site p =
      firstStepFamilyCanonicalSourceCumulant Q L T K member twist c site p := by
  unfold firstStepFamilyCanonicalSourceCumulant
  exact firstStepFamilyOriginalCumulant_transport
    (fun v => (firstTreeCanonicalInputData L T (p v)).2.2)
    (fun v => (firstTreeCanonicalInputData L' T' (p v)).2.2)
    (fun v => firstTreeSlotTransport _ _ (firstTreeCanonicalInputData_support_eq L L' T T' (p v)))
    (fun v x => firstTreeSlotTransport_position _ _ _ x)
    (fun v => firstTreeCanonicalSourceWord L T (p v))
    (fun v => firstTreeCanonicalSourceWord L' T' (p v))
    (fun v => firstTreeCanonicalSourceWord_transport L L' T T' (p v)) K member c site
    (fun v => firstTreeCanonicalInputCoefficient Q K.weights twist (p v))

/-! ## The moving objects -/

variable [LinearOrder FieldOccurrence]

omit [LinearOrder FieldOccurrence] in
theorem movingFirstSourceCombinedCumulant_packing_independent
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    movingFirstSourceCombinedCumulant L' T' K member c site p coefficient =
      movingFirstSourceCombinedCumulant L T K member c site p coefficient :=
  firstStepFamilySourceCombinedCumulant_packing_independent L L' T T' K member c site p
    coefficient

omit [LinearOrder FieldOccurrence] in
theorem movingFirstSourceUnitTerm_packing_independent
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingFirstSourceUnitTerm L' T' K member site i =
      movingFirstSourceUnitTerm L T K member site i := by
  unfold movingFirstSourceUnitTerm
  rw [movingFirstSourceCombinedCumulant_packing_independent L L' T T']

omit [LinearOrder FieldOccurrence] in
theorem movingFirstSourceSeriesTerm_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (J : Finset FirstSourceEdge) (A : J → ℂ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingFirstSourceSeriesTerm Q L' T' K member J A site i =
      movingFirstSourceSeriesTerm Q L T K member J A site i := by
  unfold movingFirstSourceSeriesTerm
  rw [movingFirstSourceCombinedCumulant_packing_independent L L' T T']

/-- **The moving signed kernel at a finite source is intrinsic** (PROVEN). -/
theorem movingFirstStepSignedBulkAt_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (A : J → ℂ) :
    movingFirstStepSignedBulkAt Q K L' T' sites y J A =
      movingFirstStepSignedBulkAt Q K L T sites y J A := by
  funext S
  unfold movingFirstStepSignedBulkAt
  simp_rw [movingFirstSourceSeriesTerm_packing_independent Q L L' T T']

/-- **The source-dependent part of the moving kernel is intrinsic** (PROVEN). -/
theorem movingFirstStepSignedSourcePartAt_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (A : J → ℂ) :
    movingFirstStepSignedSourcePartAt Q K L' T' sites y J A =
      movingFirstStepSignedSourcePartAt Q K L T sites y J A := by
  funext S
  unfold movingFirstStepSignedSourcePartAt
  simp_rw [movingFirstSourceSeriesTerm_packing_independent Q L L' T T']

omit [LinearOrder FieldOccurrence] in
theorem firstStepFamilyCanonicalSourceSeriesTerm_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (twist : Fin 3 → ℂ) (c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    firstStepFamilyCanonicalSourceSeriesTerm Q L' T' K member twist c site i =
      firstStepFamilyCanonicalSourceSeriesTerm Q L T K member twist c site i := by
  unfold firstStepFamilyCanonicalSourceSeriesTerm
  rw [firstStepFamilyCanonicalSourceCumulant_packing_independent Q L L' T T']

/-- **The moving zero-source kernel is intrinsic** (PROVEN). -/
theorem movingFirstStepSignedKernel_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) :
    movingFirstStepSignedKernel Q K L' T' c sites y =
      movingFirstStepSignedKernel Q K L T c sites y := by
  funext S
  unfold movingFirstStepSignedKernel
  simp_rw [firstStepFamilyCanonicalSourceSeriesTerm_packing_independent Q L L' T T']

/-- **The source coefficients of the moving kernel are intrinsic** (PROVEN). -/
theorem movingFirstStepBulkKernel_packing_independent
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) :
    movingFirstStepBulkKernel Q K L' T' sites y = movingFirstStepBulkKernel Q K L T sites y := by
  funext S m
  unfold movingFirstStepBulkKernel
  rw [movingFirstStepSignedKernel_packing_independent Q K L L' T T']
  simp_rw [movingFirstSourceUnitTerm_packing_independent L L' T T']

end TiltedIsing.Impl.RG

/-!
## `firstStepFamilySourceCombinedCumulant_packing_independent` (PROVEN)

```lean
theorem firstStepFamilySourceCombinedCumulant_packing_independent
    (L L' : ℕ+) (T T' : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C)
    (member : ι) (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    firstStepFamilySourceCombinedCumulant L' T' K member c site p coefficient =
      firstStepFamilySourceCombinedCumulant L T K member c site p coefficient
```

* Source: Step 6 of the proof of Proposition 5.12 [`st:first-sources`] (the mixed connected coefficient of the ORIGINAL
  fields), Lemma 5.27 [`lem:moving-first-integration`] (moving fast covariance). The packing `L, T` only anchors
  the selected patches of fat inputs (an enumeration of rows/columns); the source
  coefficient does not mention it. No premise; no constant.
* Proof: `firstStepFamilyOriginalCumulant_transport` (independent black/white
  relabelling + `gaussianCovarianceJointCumulant_naturality`), with the slot map
  `firstTreeSlotTransport` between the two packings (same physical supports,
  `firstSourceCombinedPattern_support`; words correspond,
  `firstSourceCombinedWord_transport`).
* Consequences (all PROVEN, same form `… L' T' … = … L T …`): the moving
  unit/series terms, `movingFirstStepSignedBulkAt`,
  `movingFirstStepSignedSourcePartAt`, `movingFirstStepSignedKernel` (zero-source
  kernel, via `firstStepFamilyCanonicalSourceCumulant_packing_independent`) and
  `movingFirstStepBulkKernel` (all source coefficients). Hence the packing
  witnesses of `TiedToMatchedMember` and of the family criterion
  (`FirstStepFamilyUniformSourceBounds`, `…SourceCombinedSpatialCriterion…`) may
  be exchanged freely.
-/
