-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationShift
public import TiltedIsing.Impl.Sos.SmallLocalityDiagonalTranslation

/-! # Canonical Palm realization of the raw joint carrier

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Raw edges identify the matching once. The simultaneous
common-lift transport then realizes every decoration coordinate over its
canonical Palm surface, without choosing different lifts per window.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private def unsortCube (c : Cube) : Cube := (c.2.1, c.2.2, c.1)
private def unsortAxis (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩

private def sortedBondEquiv : Bond ≃ Bond where
  toFun b := (footprintSortCube b.1, footprintSortAxis b.2)
  invFun b := (unsortCube b.1, unsortAxis b.2)
  left_inv b := by
    obtain ⟨c, i⟩ := b
    fin_cases i <;> simp [unsortCube, unsortAxis, footprintSortCube, footprintSortAxis]
  right_inv b := by
    obtain ⟨c, i⟩ := b
    fin_cases i <;> simp [unsortCube, unsortAxis, footprintSortCube, footprintSortAxis]

private theorem sortCube_unit (c : Cube) (i : Fin 3) :
    footprintSortCube (c + TiltedIsing.unitVec i) =
      footprintSortCube c + TiltedIsing.unitVec (footprintSortAxis i) := by
  fin_cases i <;> rfl

private def sortedPlaquetteEquiv (σ : Cube → Bool) :
    SurfacePlaquette (fun c => σ (footprintSortCube c)) ≃ SurfacePlaquette σ :=
  sortedBondEquiv.subtypeEquiv (fun b => by
    change (σ (footprintSortCube b.1) = true ∧ σ (footprintSortCube (b.1 + TiltedIsing.unitVec b.2)) = false) ↔ _
    rw [sortCube_unit]
    rfl)

private theorem sortHex_inverse (v : HexVertex) : hmsosSortHex (hmsosUnsortHex v) = v := by
  obtain ⟨p, b⟩ := v
  cases b <;> ext <;> simp [hmsosSortHex, hmsosUnsortHex] <;> omega

private theorem unsortHex_inverse (v : HexVertex) : hmsosUnsortHex (hmsosSortHex v) = v := by
  obtain ⟨p, b⟩ := v
  cases b <;> ext <;> simp [hmsosSortHex, hmsosUnsortHex] <;> omega

private theorem sortHex_injective : Function.Injective hmsosSortHex :=
  Function.LeftInverse.injective unsortHex_inverse

/-- Sorting the spin permutes its actual projected triangles, including
all black/white offsets, on the whole cube carrier. -/
theorem hmsosSortedSurface_membership (σ : Cube → Bool) (e : HexVertex × HexVertex) :
    e ∈ surfacePlaquetteImage (fun c => σ (footprintSortCube c)) ↔
      (hmsosSortHex e.1, hmsosSortHex e.2) ∈ surfacePlaquetteImage σ := by
  have hedge (q : SurfacePlaquette (fun c => σ (footprintSortCube c))) :
      (hmsosSortHex (surfacePlaquetteEdge _ q).1,
        hmsosSortHex (surfacePlaquetteEdge _ q).2) =
        surfacePlaquetteEdge σ (sortedPlaquetteEquiv σ q) := by
    obtain ⟨⟨c, i⟩, hq⟩ := q
    change (hmsosSortHex (plaquetteEdge c i).1, hmsosSortHex (plaquetteEdge c i).2) =
      plaquetteEdge (footprintSortCube c) (footprintSortAxis i)
    have h := hmsosSortHex_plaquetteEdge c i
    fin_cases i <;> simpa [footprintSortAxis] using h
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨sortedPlaquetteEquiv σ q, (hedge q).symm⟩
  · rintro ⟨q, hq⟩
    let p := (sortedPlaquetteEquiv σ).symm q
    refine ⟨p, ?_⟩
    have h := hedge p
    rw [(sortedPlaquetteEquiv σ).apply_symm_apply] at h
    have he := h.trans hq
    exact Prod.ext (sortHex_injective (congrArg Prod.fst he))
      (sortHex_injective (congrArg Prod.snd he))

/-- The canonical Palm lift has exactly the raw matching edge indicators
used by the joint statement, without a lift-normalization assumption. -/
theorem hmsosPalmPlanarReference_rawMatching (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    (fun e : HexVertex × HexVertex => decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ (hmsosPalmPlanarReference M he).tiling)) =
      hmsosRawMatchingObservation M := by
  funext e
  apply Bool.decide_congr
  change (hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈
    surfacePlaquetteImage (fun c => matchingSurface M (footprintSortCube c + (1, 1, 1))) ↔
      e ∈ surfacePlaquetteImage (matchingSurface M)
  rw [hmsosSortedSurface_membership (fun c => matchingSurface M (c + (1, 1, 1)))
    (hmsosUnsortHex e.1, hmsosUnsortHex e.2), sortHex_inverse, sortHex_inverse]
  exact Set.ext_iff.mp (sosLocalitySpinShift_surfaceImage_diagonal 1 (matchingSurface M)) e

/-- A raw valid sample has one compatible realization over the canonical
Palm reference. Every finite-window observation is preserved by the
same simultaneous shift of the whole family. -/
theorem hmsosPhysicalLocalLimit_canonicalRealization
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    ∃ σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he),
      ∀ A, ω.2 A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A := by
  obtain ⟨φ, σ, hφ, hσ⟩ := hω
  let τ := hmsosPalmPlanarReference M he
  have hraw : (fun e : HexVertex × HexVertex => decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) =
      (fun e : HexVertex × HexVertex => decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ τ.tiling)) :=
    hφ.symm.trans (hM.symm.trans (hmsosPalmPlanarReference_rawMatching M he).symm)
  have ht : φ.tiling = τ.tiling := by
    ext e
    have h := congrFun hraw (hmsosSortHex e.1, hmsosSortHex e.2)
    simp only [unsortHex_inverse] at h
    exact decide_eq_decide.mp h
  obtain ⟨k, hk⟩ := hmsosPlanarReference_commonLiftShift φ τ ht
  refine ⟨hmsosPlanarConfigurationShift φ τ k hk σ, ?_⟩
  intro A
  exact (hσ A).trans (hmsosPlanarConfigurationShift_observation φ τ k hk σ A).symm

/-- Every valid raw sample with its canonical proper matching admits the
proved countable Palm marked-patch decoder on every finite window. -/
theorem hmsosPhysicalLocalLimit_rawPalmMarkedPatchCover
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (F : Finset HexCoord) :
    ∃ p : HmsosPalmMarkedPatch F, (M, ω.2) ∈ hmsosPalmMarkedPatchCylinder p.val := by
  obtain ⟨σ, hσ⟩ := hmsosPhysicalLocalLimit_canonicalRealization ω hω M hM he
  obtain ⟨p, hp⟩ := hmsosPhysicalLocalLimit_palmMarkedPatchCover F M he σ
  refine ⟨p, hp.1, ?_⟩
  rw [hσ p.val.2.1]
  exact congrArg Sum.inl hp.2

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosSortedSurface_membership`

```lean
theorem hmsosSortedSurface_membership (σ : Cube → Bool) (e : HexVertex × HexVertex) :
    e ∈ surfacePlaquetteImage (fun c => σ (footprintSortCube c)) ↔
      (hmsosSortHex e.1, hmsosSortHex e.2) ∈ surfacePlaquetteImage σ
```

### `hmsosPalmPlanarReference_rawMatching`

```lean
theorem hmsosPalmPlanarReference_rawMatching (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    (fun e : HexVertex × HexVertex => decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ (hmsosPalmPlanarReference M he).tiling)) =
      hmsosRawMatchingObservation M
```

### `hmsosPhysicalLocalLimit_canonicalRealization`

```lean
theorem hmsosPhysicalLocalLimit_canonicalRealization
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    ∃ σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he),
      ∀ A, ω.2 A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A
```

### `hmsosPhysicalLocalLimit_rawPalmMarkedPatchCover`

```lean
theorem hmsosPhysicalLocalLimit_rawPalmMarkedPatchCover
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (F : Finset HexCoord) :
    ∃ p : HmsosPalmMarkedPatch F, (M, ω.2) ∈ hmsosPalmMarkedPatchCylinder p.val
```
-/
