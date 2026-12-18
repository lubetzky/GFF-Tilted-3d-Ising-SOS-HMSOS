-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.ProperLiftUnconditional
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitOrientationDensities

/-! # Raw matching patches for Palm reference heights

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]; the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. Integrated heights are continuous
functions of the raw matching. Thus the lifted-patch agreement in the
proper-lift provider is a clopen cylinder, rather than additional
infinite height data. This is the reference part of the Palm decoder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem continuous_integerIntegral (f : ℤ → PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Continuous (f z)) (z : ℤ) :
    Continuous (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (continuous_const : Continuous (fun _ : PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
          fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) - f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        simp only [sub_add_cancel] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

/-- The integrated height at a fixed anchor uses finitely many raw
orientation coordinates along its integration path (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]). -/
theorem hmsosMatchingHeight_continuous (p : HexCoord) :
    Continuous (fun M : PlaneHoneycombMatching => matchingHeight M p) := by
  have he (q : HexCoord) : Continuous (fun M : PlaneHoneycombMatching =>
      matchingEastStep M q) := by
    let g : Fin 3 → ℤ := fun i => if i = 0 then -1 else 0
    exact (continuous_of_discreteTopology : Continuous g).comp
      ((continuous_apply (blackVertex q)).comp continuous_subtype_val)
  have hn (q : HexCoord) : Continuous (fun M : PlaneHoneycombMatching =>
      matchingNorthStep M q) := by
    let g : Fin 3 → ℤ := fun i => if i = 1 then -1 else 0
    exact (continuous_of_discreteTopology : Continuous g).comp
      ((continuous_apply (whiteVertex q)).comp continuous_subtype_val)
  exact (continuous_integerIntegral (fun y M => matchingNorthStep M (0, y))
    (fun y => hn (0, y)) p.2).add
    (continuous_integerIntegral (fun x M => matchingEastStep M (x, p.2))
      (fun x => he (x, p.2)) p.1)

/-- The finite lifted patch has a discrete finite tuple as its value.
The integrated heights in the tuple are functions of the raw matching. -/
def hmsosPalmPatchObservation (W : Finset HexCoord) (M : PlaneHoneycombMatching) :
    {p : HexCoord // p ∈ W} → Fin 3 × ℤ :=
  fun p => (M.val (blackVertex p.val), matchingHeight M p.val)

theorem hmsosPalmPatchObservation_continuous (W : Finset HexCoord) :
    Continuous (hmsosPalmPatchObservation W) := by
  apply continuous_pi
  intro p
  exact ((continuous_apply (blackVertex p.val)).comp continuous_subtype_val).prodMk
    (hmsosMatchingHeight_continuous p.val)

/-- Each exact lifted-patch value is a clopen event on raw matchings. -/
theorem hmsosPalmPatchCylinder_isClopen (W : Finset HexCoord)
    (a : {p : HexCoord // p ∈ W} → Fin 3 × ℤ) :
    IsClopen {M : PlaneHoneycombMatching | hmsosPalmPatchObservation W M = a} := by
  exact (isClopen_discrete ({a} : Set ({p : HexCoord // p ∈ W} → Fin 3 × ℤ))).preimage
    (hmsosPalmPatchObservation_continuous W)

/-- The finite tuple records exactly the lifted-patch agreement. -/
theorem hmsosPalmPatchObservation_eq_iff (W : Finset HexCoord)
    (M N : PlaneHoneycombMatching) :
    hmsosPalmPatchObservation W M = hmsosPalmPatchObservation W N ↔
      liftedDiagonalPatchAgreement M N W := by
  constructor
  · intro h p hp
    exact Prod.mk.inj (congrFun h ⟨p, hp⟩)
  · intro h
    funext p
    exact Prod.ext (h p.val p.property).1 (h p.val p.property).2

/-- Any proper rooted reference has a finite clopen raw-matching patch
which determines its physical heights on the prescribed finite window.
Comparison matchings need no graph or properness premise. -/
theorem hmsosPhysicalLocalLimit_referencePatch
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset (ℤ × ℤ)) :
    ∃ W : Finset HexCoord, 0 ∈ W ∧
      ∀ N : PlaneHoneycombMatching,
        hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M →
        ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
          TiltedIsing.columnHeight (matchingSurface M) z := by
  obtain ⟨W, hW, _, _, hdet⟩ :=
    positive_density_proper_lift_finite_patch_of_fiber_conclusions M hgraph F 0 hroot
  exact ⟨W, hW, fun N h => hdet N
    ((hmsosPalmPatchObservation_eq_iff W M N).mp h.symm)⟩

/-- Under the stationary positive-density reference law, every sample
on the horizontal-face event has a determining clopen patch for each
finite physical window, almost surely (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
theorem hmsosPhysicalLocalLimit_referencePatch_ae (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure, M.val (blackVertex 0) = 2 →
      ∀ F : Finset (ℤ × ℤ), ∃ W : Finset HexCoord, 0 ∈ W ∧
        ∀ N : PlaneHoneycombMatching,
          hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M →
          ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
            TiltedIsing.columnHeight (matchingSurface M) z := by
  filter_upwards [positive_density_proper_lift_fibers_height_unconditional L] with M hM
  intro hroot F
  exact hmsosPhysicalLocalLimit_referencePatch M hM.2.2.1 hroot F

/-- Dependence on finitely many raw orientation coordinates, uniformly
for every pair of matchings. This retains no integrated-height input. -/
def HmsosMatchingFiniteDependence {α : Type*} (f : PlaneHoneycombMatching → α) : Prop :=
  ∃ V : Finset HexVertex, ∀ M N : PlaneHoneycombMatching,
    (∀ v ∈ V, M.val v = N.val v) → f M = f N

private theorem integerIntegral_finiteDependence
    (f : ℤ → PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, HmsosMatchingFiniteDependence (f z)) (z : ℤ) :
    HmsosMatchingFiniteDependence (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => exact ⟨∅, fun M N _ => by simp⟩
  | succ z ih =>
      obtain ⟨V, hV⟩ := ih
      obtain ⟨W, hW⟩ := hf z
      refine ⟨V ∪ W, ?_⟩
      intro M N h
      dsimp only at hV hW ⊢
      rw [integerIntegral_step, integerIntegral_step,
        hV M N (fun v hv => h v (Finset.mem_union_left W hv)),
        hW M N (fun v hv => h v (Finset.mem_union_right V hv))]
  | pred z ih =>
      obtain ⟨V, hV⟩ := ih
      obtain ⟨W, hW⟩ := hf (-(z : ℤ) - 1)
      refine ⟨V ∪ W, ?_⟩
      intro M N h
      have hm := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
      have hn := integerIntegral_step (fun q => f q N) (-(z : ℤ) - 1)
      simp only [sub_add_cancel] at hm hn
      have h₁ := hV M N (fun v hv => h v (Finset.mem_union_left W hv))
      have h₂ := hW M N (fun v hv => h v (Finset.mem_union_right V hv))
      dsimp only at h₁ h₂ ⊢
      omega

/-- Integrated height at each anchor is determined by a fixed finite set
of raw matching orientations, on the whole matching carrier. -/
theorem hmsosMatchingHeight_finiteDependence (p : HexCoord) :
    HmsosMatchingFiniteDependence (fun M => matchingHeight M p) := by
  have he (q : HexCoord) : HmsosMatchingFiniteDependence
      (fun M => matchingEastStep M q) := by
    refine ⟨{blackVertex q}, ?_⟩
    intro M N h
    simp only [matchingEastStep, h _ (Finset.mem_singleton_self _)]
  have hn (q : HexCoord) : HmsosMatchingFiniteDependence
      (fun M => matchingNorthStep M q) := by
    refine ⟨{whiteVertex q}, ?_⟩
    intro M N h
    simp only [matchingNorthStep, h _ (Finset.mem_singleton_self _)]
  obtain ⟨V, hV⟩ := integerIntegral_finiteDependence
    (fun y M => matchingNorthStep M (0, y)) (fun y => hn (0, y)) p.2
  obtain ⟨W, hW⟩ := integerIntegral_finiteDependence
    (fun x M => matchingEastStep M (x, p.2)) (fun x => he (x, p.2)) p.1
  refine ⟨V ∪ W, ?_⟩
  intro M N h
  unfold matchingHeight
  dsimp only at hV hW ⊢
  rw [hV M N (fun v hv => h v (Finset.mem_union_left W hv)),
    hW M N (fun v hv => h v (Finset.mem_union_right V hv))]

/-- A finite lifted patch is determined by finitely many unlifted
orientation coordinates, with no height information supplied externally. -/
theorem hmsosPalmPatchObservation_finiteDependence (W : Finset HexCoord) :
    HmsosMatchingFiniteDependence (hmsosPalmPatchObservation W) := by
  choose V hV using hmsosMatchingHeight_finiteDependence
  refine ⟨(W.image blackVertex) ∪ W.biUnion V, ?_⟩
  intro M N h
  funext p
  apply Prod.ext
  · exact h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩))
  · apply hV p.val M N
    intro v hv
    exact h v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p.val, p.property, hv⟩))

/-- The Palm reference decoder uses only a finite unlifted matching
patch. The comparison matching has no graph/properness hypothesis. -/
theorem hmsosPhysicalLocalLimit_rawReferencePatch
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset (ℤ × ℤ)) :
    ∃ V : Finset HexVertex, ∀ N : PlaneHoneycombMatching,
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
        TiltedIsing.columnHeight (matchingSurface M) z := by
  obtain ⟨W, _, hW⟩ := hmsosPhysicalLocalLimit_referencePatch M hgraph hroot F
  obtain ⟨V, hV⟩ := hmsosPalmPatchObservation_finiteDependence W
  exact ⟨V, fun N h => hW N (hV N M h)⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`] and the source
Palm identification at §6.2.3 [`sec:hmsos-rooting`], not registrations of the parent
physical-local-limit or GFF theorem.

- Reference hypotheses: `φ`, `τ`, and `M`, `N` range over the displayed
  whole carriers; `hends`/`hN` are the coordinate-end conclusions of the
  proved positive-density proper-lift lemma.
- Defect hypotheses: `σ`, `η` are actual compatible families, or the
  displayed complete quotient-fiber states. No trace-only list is used.
- Finite target and input quantifiers: every displayed `F`, `W`, `A`,
  `S`, `V`, patch, and cube is quantified as in its exact statement.
- Reference and list agreement: `href`, `hq`, and patch realization
  predicates are finite input comparison conditions, not hypotheses
  added to the source parent. They are discharged at the deterministic
  construction layer where the statements say so.
- Palm and Gibbs normalization: `β`, `hβ`, and the positive sector
  parameters use the actual complete physical partition function; the
  finite-volume representation keeps the complete orbit data.
- The helper `...finiteVolumeRepresentation_of_decoder` retains its
  explicit pathwise `hdecode` premise. It is not a proof that the actual
  quotient-list decoder has that premise.
- Exact decoded values, finite patch existence, full-measure covers,
  finite-volume identities, and clopen/finite-dependence conclusions
  appear verbatim below. Every existential finite patch is constructed,
  with no tail bound or uniform defect-size cutoff as a premise.

### `hmsosMatchingHeight_continuous`

```lean
theorem hmsosMatchingHeight_continuous (p : HexCoord) :
    Continuous (fun M : PlaneHoneycombMatching => matchingHeight M p)
```

### `hmsosPalmPatchObservation_continuous`

```lean
theorem hmsosPalmPatchObservation_continuous (W : Finset HexCoord) :
    Continuous (hmsosPalmPatchObservation W)
```

### `hmsosPalmPatchCylinder_isClopen`

```lean
theorem hmsosPalmPatchCylinder_isClopen (W : Finset HexCoord)
    (a : {p : HexCoord // p ∈ W} → Fin 3 × ℤ) :
    IsClopen {M : PlaneHoneycombMatching | hmsosPalmPatchObservation W M = a}
```

### `hmsosPalmPatchObservation_eq_iff`

```lean
theorem hmsosPalmPatchObservation_eq_iff (W : Finset HexCoord)
    (M N : PlaneHoneycombMatching) :
    hmsosPalmPatchObservation W M = hmsosPalmPatchObservation W N ↔
      liftedDiagonalPatchAgreement M N W
```

### `hmsosPhysicalLocalLimit_referencePatch`

```lean
theorem hmsosPhysicalLocalLimit_referencePatch
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset (ℤ × ℤ)) :
    ∃ W : Finset HexCoord, 0 ∈ W ∧
      ∀ N : PlaneHoneycombMatching,
        hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M →
        ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
          TiltedIsing.columnHeight (matchingSurface M) z
```

### `hmsosPhysicalLocalLimit_referencePatch_ae`

```lean
theorem hmsosPhysicalLocalLimit_referencePatch_ae (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure, M.val (blackVertex 0) = 2 →
      ∀ F : Finset (ℤ × ℤ), ∃ W : Finset HexCoord, 0 ∈ W ∧
        ∀ N : PlaneHoneycombMatching,
          hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M →
          ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
            TiltedIsing.columnHeight (matchingSurface M) z
```

### `hmsosMatchingHeight_finiteDependence`

```lean
theorem hmsosMatchingHeight_finiteDependence (p : HexCoord) :
    HmsosMatchingFiniteDependence (fun M => matchingHeight M p)
```

### `hmsosPalmPatchObservation_finiteDependence`

```lean
theorem hmsosPalmPatchObservation_finiteDependence (W : Finset HexCoord) :
    HmsosMatchingFiniteDependence (hmsosPalmPatchObservation W)
```

### `hmsosPhysicalLocalLimit_rawReferencePatch`

```lean
theorem hmsosPhysicalLocalLimit_rawReferencePatch
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset (ℤ × ℤ)) :
    ∃ V : Finset HexVertex, ∀ N : PlaneHoneycombMatching,
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ z ∈ F, TiltedIsing.columnHeight (matchingSurface N) z =
        TiltedIsing.columnHeight (matchingSurface M) z
```
-/
