-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedPatchAgreement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowEmbedding

/-! # Embedded-window decoding without a sheet-containment assumption

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Quotient injectivity on the fixed query/support
window suffices. A changed queried column must lie in the selected
complete component lift; an unchanged column needs no sheet membership.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The fixed finite transverse window needed for decoding. Complete
support sets from the specified planar list are retained. -/
def hmsosMarkedSpinEmbeddingWindow (φ : PlanarFootprintReference)
    (η : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) : Finset Square :=
  W.image squareOfCube ∪
    (hmsosPlanarDefectList φ η (hmsosSpinWindowTriangles φ W)).biUnion Prod.fst

/-- Injectivity on a common query/support window forces every changed
query column into the actual observation sheet. -/
theorem hmsosEmbeddedChangedCube_mem_sheet {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S B : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (B : Set Square))
    (hlistwin : ∀ d ∈ hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S, ∀ x ∈ d.1, x ∈ B)
    (c : Cube) (hcB : squareOfCube c ∈ B)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin (ψ.dot (squareOfCube c)))).1 ∈
        A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
    (hchange : σ.val c ≠ sosSpin ψ.quotientHeight.val c) : squareOfCube c ∈ S := by
  obtain ⟨D, hD, hcD⟩ := hmsosPeriodicChangedCube_component ψ σ c hchange
  have hselected : ∃ t ∈ periodicFootprintPattern ψ D,
      t.1 ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
        A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) :=
    ⟨_, hmsosPeriodicReferenceDot_mem ψ D _ hcD, Or.inl hA⟩
  have hrep : (⟨D, hmsosIsolatedSpinChange ψ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
      hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ := by
    unfold hmsosDefectListRepresentative
    apply Finset.mem_image.mpr
    refine ⟨D, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨hD, hselected⟩
  have hcover := (hsheet _ hrep).1.2.2.2.1
  dsimp only at hcover
  rw [← hcover] at hcD
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hcD
  have hdG : hmsosEmbeddedPeriodicMark ψ σ D S ∈ hmsosEmbeddedPeriodicList ψ σ
      (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S := by
    unfold hmsosEmbeddedPeriodicList
    apply Finset.mem_image.mpr
    refine ⟨D, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨hD, hselected⟩
  have hxparts : x ∈ S ∧ (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D := by
    exact (@Finset.mem_filter Square
      (fun y => (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∈ D)
      (fun y => Finset.decidableMem (QuotientAddGroup.mk y) D) S x).mp hx
  have hxB : x ∈ B := by
    apply hlistwin _ hdG
    exact (@Finset.mem_filter Square
      (fun y => (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∈ D)
      (fun y => Finset.decidableMem (QuotientAddGroup.mk y) D) S x).mpr hxparts
  have heq : x = squareOfCube c := hinj hxB hcB hxc
  exact heq ▸ hxparts.1

/-- Canonical quotient injectivity on the fixed query/support window
supplies the actual periodic decoder identity. A sheet need not contain
unchanged query columns. -/
theorem hmsosPhysicalLocalLimit_embeddedWindowSpinAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosMarkedSpinEmbeddingWindow φ η W : Set Square))
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c := by
  let A := hmsosSpinWindowTriangles φ W
  let G := hmsosEmbeddedPeriodicList ψ σ
    (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S
  have hlist : hmsosPlanarDefectList φ η A = G :=
    hmsosPhysicalLocalLimit_embeddedListAgreement φ η ψ σ hmono A S hsheet
      (fun d hd c hc => href c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, hc⟩))) hq
  have hdots : ∀ c ∈ W, (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin (ψ.dot (squareOfCube c)))).1 ∈
        A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) := by
    have heq := hmsosReferenceDot_eq_of_transitionAgreement φ
      (hmsosPeriodicPlanarReference ψ) W (fun c hc =>
        href c (Finset.mem_union_left _ (Finset.mem_union_right W hc)))
    intro c hc
    rw [hmsosPeriodicReferenceDot_projection]
    apply Finset.mem_image.mpr
    refine ⟨_, ?_, rfl⟩
    change _ ∈ hmsosSpinWindowTriangles φ W
    rw [← heq]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  intro c hc
  have hr : sosSpin ψ.quotientHeight.val c = φ.spin c :=
    (congrFun ψ.quotientHeight_spin c).trans
      (href c (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
  have hdecode : σ.val c = hmsosFiniteListSpin (sosSpin ψ.quotientHeight.val) G c := by
    by_cases hchange : σ.val c = sosSpin ψ.quotientHeight.val c
    · have hnone : ¬ ∃ d ∈ G, c ∈ d.2 := by
        rintro ⟨d, hd, hcd⟩
        exact hmsosEmbeddedPeriodicList_changedCube ψ σ _ S d hd c hcd hchange
      simp only [hmsosFiniteListSpin, hnone, ↓reduceIte, hchange]
    · have hS : squareOfCube c ∈ S := by
        apply hmsosEmbeddedChangedCube_mem_sheet ψ σ A S
          (hmsosMarkedSpinEmbeddingWindow φ η W) hsheet hinj ?_ c ?_ (hdots c hc) hchange
        · intro d hd x hx
          apply Finset.mem_union_right
          apply Finset.mem_biUnion.mpr
          refine ⟨d, ?_, hx⟩
          rw [hlist]
          exact hd
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
      exact hmsosPhysicalLocalLimit_finiteVolumeSpinDecode ψ σ _ S c hS (hdots c hc)
  rw [hdecode, hmsosPlanarDecodedSpin_finite_window φ η W c hc]
  change hmsosFiniteListSpin (sosSpin ψ.quotientHeight.val) G c =
    hmsosFiniteListSpin φ.spin (hmsosPlanarDefectList φ η A) c
  rw [hlist]
  simp only [hmsosFiniteListSpin, hr]

/-- Exact embedded-window agreement of both physical heights, with
canonical quotient injectivity in place of sheet containment. -/
theorem hmsosPhysicalLocalLimit_embeddedWindowPhysicalAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (F : Finset Square) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ
      (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η (hmsosPhysicalTransitionWindow φ η F),
      ψ.sortSpin c = φ.spin c)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosMarkedSpinEmbeddingWindow φ η (hmsosPhysicalTransitionWindow φ η F) : Set Square))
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
  have hs := hmsosPhysicalLocalLimit_embeddedWindowSpinAgreement φ η ψ σ hmono
    (hmsosPhysicalTransitionWindow φ η F) S hsheet href hinj hq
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

### `hmsosEmbeddedChangedCube_mem_sheet`

```lean
theorem hmsosEmbeddedChangedCube_mem_sheet {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S B : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ A S)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (B : Set Square))
    (hlistwin : ∀ d ∈ hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S, ∀ x ∈ d.1, x ∈ B)
    (c : Cube) (hcB : squareOfCube c ∈ B)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin (ψ.dot (squareOfCube c)))).1 ∈
        A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
    (hchange : σ.val c ≠ sosSpin ψ.quotientHeight.val c) : squareOfCube c ∈ S
```

### `hmsosPhysicalLocalLimit_embeddedWindowSpinAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedWindowSpinAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (W : Finset Cube) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ (hmsosSpinWindowTriangles φ W) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η W, ψ.sortSpin c = φ.spin c)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosMarkedSpinEmbeddingWindow φ η W : Set Square))
    (hq : hmsosPlanarMarkedObservation φ η (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) :
    ∀ c ∈ W, σ.val c = hmsosPlanarDecodedSpin φ η c
```

### `hmsosPhysicalLocalLimit_embeddedWindowPhysicalAgreement`

```lean
theorem hmsosPhysicalLocalLimit_embeddedWindowPhysicalAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (η : HmsosPlanarDefectConfiguration φ)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (F : Finset Square) (S : Finset Square)
    (hsheet : HmsosObservationSheet ψ σ
      (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ η F)) S)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ η (hmsosPhysicalTransitionWindow φ η F),
      ψ.sortSpin c = φ.spin c)
    (hinj : Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosMarkedSpinEmbeddingWindow φ η (hmsosPhysicalTransitionWindow φ η F) : Set Square))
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
