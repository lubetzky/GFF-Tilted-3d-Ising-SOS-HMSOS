-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCertifiedPatches

/-! # Certified marked inputs determine embedded periodic windows

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The observation's own faithfulness supplies the
complete sheet and list. The raw certificate supplies all reference
queries, and quotient injection supplies changed-query sheet membership.
No planar extension of a finite-volume gas state is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open scoped Classical
noncomputable section

/-- The fixed finite transverse set whose canonical quotient must embed
for one certified physical-window computation. -/
def hmsosCertifiedPatchEmbeddingWindow (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    Finset Square :=
  let C := hmsosPalmCertifiedPatchCertificate F p
  hmsosMarkedSpinEmbeddingWindow (hmsosPalmPlanarReference C.matching C.ends) C.family
    (hmsosPhysicalTransitionWindow (hmsosPalmPlanarReference C.matching C.ends) C.family F)

/-- For each certified patch the embedding condition holds eventually
along every admissible winding sequence. The threshold is chosen after
the patch and is independent of its finite-volume extension. -/
theorem hmsosCertifiedPatch_embedding_eventually
    (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    ∀ᶠ k in atTop, Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus (n k) (Θ₁ k) (Θ₂ k)))
      (hmsosCertifiedPatchEmbeddingWindow F p : Set Square) := by
  obtain ⟨B, hB⟩ := hmsosFiniteWindow_embedding (hmsosCertifiedPatchEmbeddingWindow F p)
  filter_upwards [hw.1.eventually_ge_atTop B,
    (hmsosWindings_first_tendsto_atTop n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw).eventually_ge_atTop B]
    with k hn hΘ₁
  exact hB _ _ _ hn hΘ₁

/-- Native periodic agreement for a certified raw input. Reference
normalization is stated explicitly as an identity of the actual spins;
the observation sheet and all its changed-cube data are extracted from
the original faithful observation, rather than assumed separately. -/
theorem hmsosCertifiedPatch_periodicAgreement {n Θ₁ Θ₂ : ℕ+}
    (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F)
    (N : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (D : HmsosCommonDecoration)
    (hp : (hmsosRawMatchingObservation N, D) ∈ hmsosRawPalmMarkedPatchCylinder p.val)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (href : ∀ c, ψ.sortSpin c = hmsosPalmSortedReferenceSpin N c)
    (ho : HmsosCommonObservationFaithful ψ σ p.val.2.1 (D p.val.2.1))
    (hinj : Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosCertifiedPatchEmbeddingWindow F p : Set Square)) :
    (fun z : {z : HexCoord // z ∈ F} =>
      (hmsosReferencePhysicalHeight (hmsosPeriodicPlanarReference ψ) z.val,
        hmsosPhysicalHeightOfSpin σ.val z.val)) = hmsosPalmCertifiedPatchDecode F p := by
  let C := hmsosPalmCertifiedPatchCertificate F p
  let φ := hmsosPalmPlanarReference C.matching C.ends
  let W := hmsosPhysicalTransitionWindow φ C.family F
  have hpatch := (hmsosRawPalmMarkedPatchCylinder_matching p.val N D).mp hp
  have hD : D p.val.2.1 = .inl p.val.2.2 := hpatch.2
  rw [hD] at ho
  obtain ⟨S, hsheet, hlist⟩ := ho
  have htri : p.val.2.1 = hmsosSpinWindowTriangles φ W := C.triangles
  have hq : hmsosPlanarMarkedObservation φ C.family (hmsosSpinWindowTriangles φ W) =
      Quotient.mk hmsosPlanarCommonListSetoid
        (hmsosEmbeddedPeriodicList ψ σ
          ((hmsosSpinWindowTriangles φ W).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S) := by
    rw [← htri]
    exact C.list.symm.trans hlist
  have hresult := hmsosPhysicalLocalLimit_embeddedWindowPhysicalAgreement φ C.family ψ σ hmono F S
    (htri ▸ hsheet) (fun c hc => (href c).trans (C.fixesReference N hpatch.1 c hc)) hinj hq
  funext z
  apply Prod.ext
  · simpa only [hmsosPalmCertifiedPatchDecode, hmsosPalmDecodedWindow,
      hmsosPalmPlanarReference_physicalHeight, φ, C]
      using (hresult z.val z.property).1
  · exact (hresult z.val z.property).2

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for §6.2.3 [`sec:hmsos-rooting`]; §6.3.2 [`sec:physical-local-limit`]. No physical-local-limit or GFF parent is registered here.

* Complete atoms and their weights are the actual full physical Gibbs
  carriers and partition functions. The section reindexing retains the
  original `q.out` observation and every decoration coordinate.
* Periods, finite windows, patches, and winding sequences have exactly
  the types and quantifier order displayed below. A fixed-patch
  embedding threshold is not a cutoff on the sampled defects.
* Raw support and marginal hypotheses `hvalid`, `hmarg` are explicit
  conclusions to be supplied by the joint and reference statements.
  No independent physical coupling is assumed. `hpos` is the source's
  positive horizontal-face probability.
* Reference comparison `href`, actual fiber monotonicity `hmono`,
  observation faithfulness `ho`, and quotient embedding `hinj`, where
  displayed, remain explicit deterministic comparison conditions.
  In particular this module does not assert faithfulness after a change
  of orbit representative without proving that geometric transport.
* Certificates quantify over every extension of their finite raw input.
  Their realizing matching and compatible family are auxiliary evidence;
  the observed codes still have a countable carrier.
* Each conclusion is exactly the final type below: measurable transport,
  measure equality, clopen cover, pathwise window identity, or normalized
  decoded coupling. Candidate couplings are not asserted to be physical
  local limits or stationary ergodic laws by definition.

### `hmsosCertifiedPatchEmbeddingWindow`

```lean
def hmsosCertifiedPatchEmbeddingWindow (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    Finset Square
```

### `hmsosCertifiedPatch_embedding_eventually`

```lean
theorem hmsosCertifiedPatch_embedding_eventually
    (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    ∀ᶠ k in atTop, Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus (n k) (Θ₁ k) (Θ₂ k)))
      (hmsosCertifiedPatchEmbeddingWindow F p : Set Square)
```

### `hmsosCertifiedPatch_periodicAgreement`

```lean
theorem hmsosCertifiedPatch_periodicAgreement {n Θ₁ Θ₂ : ℕ+}
    (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F)
    (N : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (D : HmsosCommonDecoration)
    (hp : (hmsosRawMatchingObservation N, D) ∈ hmsosRawPalmMarkedPatchCylinder p.val)
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (href : ∀ c, ψ.sortSpin c = hmsosPalmSortedReferenceSpin N c)
    (ho : HmsosCommonObservationFaithful ψ σ p.val.2.1 (D p.val.2.1))
    (hinj : Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosCertifiedPatchEmbeddingWindow F p : Set Square)) :
    (fun z : {z : HexCoord // z ∈ F} =>
      (hmsosReferencePhysicalHeight (hmsosPeriodicPlanarReference ψ) z.val,
        hmsosPhysicalHeightOfSpin σ.val z.val)) = hmsosPalmCertifiedPatchDecode F p
```
-/
