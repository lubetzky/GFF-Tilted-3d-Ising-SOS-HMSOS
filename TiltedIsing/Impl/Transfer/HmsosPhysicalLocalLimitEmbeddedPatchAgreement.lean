-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMonotonicity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPatchAgreement

/-! # Embedded finite-volume common-list anchoring

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The actual full periodic list on an observation
sheet has the retained monotonicities needed to fix its common lift
from finite reference data. No planar extension of the periodic gas
state, and no bound on the changed heights, is assumed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
noncomputable local instance embeddedPatchSitesDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- The actual torus dot is the canonical quotient image of its planar
sorting dot, with the cyclic triangle relabelling included. -/
theorem hmsosPeriodicReferenceDot_projection {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.dot x))).1 =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂
        (planarFootprintDot (hmsosPeriodicPlanarReference ψ).spin x).1 := by
  have hh : TiltedIsing.columnHeight (hmsosPeriodicPlanarReference ψ).spin x = ψ.height x := rfl
  simp only [projectPeriodicTile, surfacePlaquetteEdge, PeriodicFootprintReference.dot,
    planarFootprintDot, footprintStackDot, plaquetteEdge, hmsosPlanarTriangleProjection,
    hmsosSortHex, diagProj, blackVertex, whiteVertex, Prod.fst, Prod.snd, hh,
    Prod.sub_def, Bool.true_eq_false, ↓reduceIte]
  congr 1
  ext <;> simp <;> ring

/-- All actual marks on an observation sheet retain the physical
monotonicities. Embedding, including the neighbourhood, is exactly the
conclusion recorded in `HmsosObservationSheet`. -/
theorem hmsosObservationSheet_list_localMonotonicity {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (A : Finset HexVertex) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S) :
    ∀ d ∈ hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S,
      HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) d) := by
  intro d hd
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
  have hrep : (⟨D, hmsosIsolatedSpinChange ψ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
      hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ := by
    exact Finset.mem_image.mpr ⟨D, hD, rfl⟩
  have hemb := (hsheet _ hrep).1
  exact hmsosEmbeddedPeriodicMark_localMonotonicity ψ σ hmono D
    (Finset.mem_filter.mp hD).1 S hemb.2.2.1 hemb.2.2.2.1

/-- Equality in the common-lift quotient becomes literal equality of
the complete planar and periodic lists. Reference agreement is required
only at the changed cubes of the fixed planar list. -/
theorem hmsosPhysicalLocalLimit_embeddedListAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (A : Finset HexVertex) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S)
    (href : ∀ d ∈ hmsosPlanarDefectList φ η A, ∀ c ∈ d.2, ψ.sortSpin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ η A =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    hmsosPlanarDefectList φ η A =
      hmsosEmbeddedPeriodicList ψ σ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S := by
  apply hmsosCommonList_eq_of_finiteReferenceAgreement φ (hmsosPeriodicPlanarReference ψ)
  · intro d hd
    exact η.admissible d ((mem_hmsosPlanarDefectList φ η A d).mp hd).1
  · exact hmsosObservationSheet_list_localMonotonicity ψ σ hmono A S hsheet
  · exact href
  · exact hq

/-- Exact finite-volume spin agreement once the queried sorting columns
and their reference-dot triangles belong to the specified sheet and
window. The comparison uses quotient list values, rather than assuming
a common anchored list as input. -/
theorem hmsosPhysicalLocalLimit_embeddedSpinPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ W, squareOfCube c ∈ S)
    (hdots : ∀ c ∈ W, (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin (ψ.dot (squareOfCube c)))).1 ∈
        (hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c := by
  have hlist := hmsosPhysicalLocalLimit_embeddedListAgreement φ η ψ σ hmono
    (hmsosSpinWindowTriangles φ W) S hsheet (fun d hd c hc =>
      href c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, hc⟩))) hq
  intro c hc
  rw [hmsosPhysicalLocalLimit_finiteVolumeSpinDecode ψ σ _ S c
      (hcolumns c hc) (hdots c hc),
    hmsosPlanarDecodedSpin_finite_window φ η W c hc, ← hlist]
  have hr : sosSpin ψ.quotientHeight.val c = φ.spin c :=
    (congrFun ψ.quotientHeight_spin c).trans
      (href c (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
  simp only [hmsosFiniteListSpin, hr]

/-- Reference transition tests discharge the reference-dot incidence
condition in the embedded spin decoder. Only the observation sheet and
the inclusion of queried columns remain as geometric window data. -/
theorem hmsosPhysicalLocalLimit_embeddedPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ W, squareOfCube c ∈ S)
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c := by
  apply hmsosPhysicalLocalLimit_embeddedSpinPatchAgreement φ η ψ σ hmono W S hsheet href hcolumns
  · have hdots := hmsosReferenceDot_eq_of_transitionAgreement φ
      (hmsosPeriodicPlanarReference ψ) W (fun c hc =>
        href c (Finset.mem_union_left _ (Finset.mem_union_right W hc)))
    intro c hc
    rw [hmsosPeriodicReferenceDot_projection]
    apply Finset.mem_image.mpr
    refine ⟨_, ?_, rfl⟩
    rw [← hdots]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  · exact hq

/-- Embedded finite-volume marked-patch agreement for the actual pair
of physical heights. Four transition queries per physical square are
sufficient; no height or defect-size cutoff occurs. -/
theorem hmsosPhysicalLocalLimit_embeddedPhysicalPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (F : Finset Square) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ
      (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η (hmsosPhysicalTransitionWindow φ η F),
      ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ hmsosPhysicalTransitionWindow φ η F, squareOfCube c ∈ S)
    (hq : hmsosPlanarMarkedObservation φ η
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)).image
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ z ∈ F,
      hmsosReferencePhysicalHeight (hmsosPeriodicPlanarReference ψ) z =
        hmsosReferencePhysicalHeight φ z ∧
      hmsosPhysicalHeightOfSpin σ.val z =
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z := by
  have hs := hmsosPhysicalLocalLimit_embeddedPatchAgreement φ η ψ σ hmono
    (hmsosPhysicalTransitionWindow φ η F) S hsheet href hcolumns hq
  have he : HasFiberEnds 1 σ.val := by
    intro c
    exact physicalHmsosQuotientSpin_ends σ hmono (c.2.2, c.1, c.2.1)
  have height_unique (a b : ℤ)
      (hl : decide (a - 1 < b) = decide (a - 1 < a))
      (hh : decide (a < b) = decide (a < a)) : b = a := by
    have hlo : a - 1 < b := of_decide_eq_true (hl.trans (decide_eq_true (by omega)))
    have hhi : ¬ a < b := of_decide_eq_false (hh.trans (by simp))
    omega
  intro z hz
  have hmem (c : Cube) (hc : c ∈
      ({(z.2, hmsosReferencePhysicalHeight φ z - 1, z.1),
        (z.2, hmsosReferencePhysicalHeight φ z, z.1),
        (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z - 1, z.1),
        (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z, z.1)} : Finset Cube)) :
      c ∈ hmsosPhysicalTransitionWindow φ η F :=
    Finset.mem_biUnion.mpr ⟨z, hz, hc⟩
  constructor
  · apply height_unique
    · have h := href _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hmem (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) (by simp))))
      change (hmsosPeriodicPlanarReference ψ).spin
        (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) =
        φ.spin (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) at h
      rw [hmsosReferencePhysicalHeight_graph, hmsosReferencePhysicalHeight_graph] at h
      exact h
    · have h := href _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hmem (z.2, hmsosReferencePhysicalHeight φ z, z.1) (by simp))))
      change (hmsosPeriodicPlanarReference ψ).spin
        (z.2, hmsosReferencePhysicalHeight φ z, z.1) =
        φ.spin (z.2, hmsosReferencePhysicalHeight φ z, z.1) at h
      rw [hmsosReferencePhysicalHeight_graph, hmsosReferencePhysicalHeight_graph] at h
      exact h
  · apply height_unique
    · have h := hs _ (hmem (z.2,
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z - 1, z.1) (by simp))
      rw [hmsosPhysicalHeightOfSpin_graph _ he hmono.2,
        hmsosPlanarDecodedSpin_physicalGraph] at h
      exact h
    · have h := hs _ (hmem (z.2,
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z, z.1) (by simp))
      rw [hmsosPhysicalHeightOfSpin_graph _ he hmono.2,
        hmsosPlanarDecodedSpin_physicalGraph] at h
      exact h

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

### `hmsosPeriodicReferenceDot_projection`

```lean
theorem hmsosPeriodicReferenceDot_projection {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.dot x))).1 =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂
        (planarFootprintDot (hmsosPeriodicPlanarReference ψ).spin x).1
```

### `hmsosObservationSheet_list_localMonotonicity`

```lean
theorem hmsosObservationSheet_list_localMonotonicity {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (A : Finset HexVertex) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S) :
    ∀ d ∈ hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S,
      HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) d)
```

### `hmsosPhysicalLocalLimit_embeddedListAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedListAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (A : Finset HexVertex) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S)
    (href : ∀ d ∈ hmsosPlanarDefectList φ η A, ∀ c ∈ d.2, ψ.sortSpin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ η A =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    hmsosPlanarDefectList φ η A =
      hmsosEmbeddedPeriodicList ψ σ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S
```

### `hmsosPhysicalLocalLimit_embeddedSpinPatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedSpinPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ W, squareOfCube c ∈ S)
    (hdots : ∀ c ∈ W, (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin (ψ.dot (squareOfCube c)))).1 ∈
        (hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c
```

### `hmsosPhysicalLocalLimit_embeddedPatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ W, squareOfCube c ∈ S)
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c
```

### `hmsosPhysicalLocalLimit_embeddedPhysicalPatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedPhysicalPatchAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (F : Finset Square) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ
      (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η (hmsosPhysicalTransitionWindow φ η F),
      ψ.sortSpin c = φ.spin c)
    (hcolumns : ∀ c ∈ hmsosPhysicalTransitionWindow φ η F, squareOfCube c ∈ S)
    (hq : hmsosPlanarMarkedObservation φ η
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)).image
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ z ∈ F,
      hmsosReferencePhysicalHeight (hmsosPeriodicPlanarReference ψ) z =
        hmsosReferencePhysicalHeight φ z ∧
      hmsosPhysicalHeightOfSpin σ.val z =
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ η) z
```
-/
