-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPatchAnchoring

/-! # Finite patch agreement of the actual planar decoder

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The finite reference certificate fixes the common
lift of the complete list. Two additional transition cubes per sorting
column locate the reference dots. Consequently finite reference spins
and one common-list value determine every spin in the queried window.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The two reference transition cubes on each sorting column queried
by a finite spin window. -/
def hmsosReferenceTransitionCubes (φ : PlanarFootprintReference) (W : Finset Cube) :
    Finset Cube :=
  W.biUnion (fun c =>
    {(c.1, c.2.1, TiltedIsing.columnHeight φ.spin (squareOfCube c) - 1),
      (c.1, c.2.1, TiltedIsing.columnHeight φ.spin (squareOfCube c))})

/-- Agreement at the two transition cubes fixes the reference charge
height and hence its projected sorting dot. -/
theorem hmsosReferenceDot_eq_of_transitionAgreement
    (φ τ : PlanarFootprintReference) (W : Finset Cube)
    (href : ∀ c ∈ hmsosReferenceTransitionCubes φ W, τ.spin c = φ.spin c) :
    hmsosSpinWindowTriangles τ W = hmsosSpinWindowTriangles φ W := by
  apply Finset.image_congr
  intro c hc
  have hmem (k : ℤ) (hk : k = TiltedIsing.columnHeight φ.spin (squareOfCube c) - 1 ∨
      k = TiltedIsing.columnHeight φ.spin (squareOfCube c)) :
      (c.1, c.2.1, k) ∈ hmsosReferenceTransitionCubes φ W := by
    apply Finset.mem_biUnion.mpr
    refine ⟨c, hc, ?_⟩
    rcases hk with rfl | rfl <;> simp
  have hlow := href _ (hmem _ (Or.inl rfl))
  have hhigh := href _ (hmem _ (Or.inr rfl))
  simp only [footprintStack_graph τ.spin τ.monotone (τ.ends 2) (c.1, c.2.1),
    footprintStack_graph φ.spin φ.monotone (φ.ends 2) (c.1, c.2.1)] at hlow hhigh
  change decide (TiltedIsing.columnHeight φ.spin (squareOfCube c) - 1 <
    TiltedIsing.columnHeight τ.spin (squareOfCube c)) =
    decide (TiltedIsing.columnHeight φ.spin (squareOfCube c) - 1 <
      TiltedIsing.columnHeight φ.spin (squareOfCube c)) at hlow
  change decide (TiltedIsing.columnHeight φ.spin (squareOfCube c) <
    TiltedIsing.columnHeight τ.spin (squareOfCube c)) =
    decide (TiltedIsing.columnHeight φ.spin (squareOfCube c) <
      TiltedIsing.columnHeight φ.spin (squareOfCube c)) at hhigh
  have heq : TiltedIsing.columnHeight τ.spin (squareOfCube c) =
      TiltedIsing.columnHeight φ.spin (squareOfCube c) := by
    have hl : TiltedIsing.columnHeight φ.spin (squareOfCube c) - 1 <
        TiltedIsing.columnHeight τ.spin (squareOfCube c) := by
      apply of_decide_eq_true
      rw [hlow]
      exact decide_eq_true (by omega)
    have hh : ¬ TiltedIsing.columnHeight φ.spin (squareOfCube c) <
        TiltedIsing.columnHeight τ.spin (squareOfCube c) := by
      apply of_decide_eq_false
      rw [hhigh]
      simp
    omega
  simp only [planarFootprintDot, footprintStackDot, squareOfCube] at heq ⊢
  rw [heq]

/-- A finite certificate for the actual decoded spin window: queried
reference spins, reference-dot transitions, and every changed cube in
the complete local list. It is finite without bounding defect sizes. -/
def hmsosSpinPatchCertificate (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) : Finset Cube :=
  W ∪ hmsosReferenceTransitionCubes φ W ∪
    (hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W)).biUnion Prod.snd

/-- Exact finite-patch agreement for planar realizations of the source
quotient observations. The reference agreement is finite; complete
lists are compared in their common-lift quotient, not pre-anchored. -/
theorem hmsosPhysicalLocalLimit_spinPatchAgreement
    (φ τ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (η : HmsosPlanarDefectConfiguration τ)
    (W : Finset Cube)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ σ W, τ.spin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ σ (hmsosSpinWindowTriangles φ W) =
      hmsosPlanarMarkedObservation τ η (hmsosSpinWindowTriangles φ W)) :
    ∀ c ∈ W, hmsosPlanarDecodedSpin τ η c = hmsosPlanarDecodedSpin φ σ c := by
  let A := hmsosSpinWindowTriangles φ W
  have hdot : hmsosSpinWindowTriangles τ W = A := by
    apply hmsosReferenceDot_eq_of_transitionAgreement φ τ W
    intro c hc
    exact href c (Finset.mem_union_left _ (Finset.mem_union_right W hc))
  have hlist : hmsosPlanarDefectList φ σ A = hmsosPlanarDefectList τ η A := by
    apply hmsosCommonList_eq_of_finiteReferenceAgreement φ τ
    · intro d hd
      exact σ.admissible d ((mem_hmsosPlanarDefectList φ σ A d).mp hd).1
    · intro d hd
      exact (η.admissible d ((mem_hmsosPlanarDefectList τ η A d).mp hd).1).2.2.2.2.1
    · intro d hd c hc
      exact href c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, hc⟩))
    · exact hq
  intro c hc
  rw [hmsosPlanarDecodedSpin_finite_window τ η W c hc,
    hmsosPlanarDecodedSpin_finite_window φ σ W c hc, hdot, hlist]
  have hr := href c (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
  simp only [hmsosFiniteListSpin, hr]

/-- Four transition tests per physical square: the reference column
and the decoded column, each just below and at its graph height. -/
def hmsosPhysicalTransitionWindow (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (F : Finset Square) : Finset Cube :=
  F.biUnion (fun z =>
    {(z.2, hmsosReferencePhysicalHeight φ z - 1, z.1),
      (z.2, hmsosReferencePhysicalHeight φ z, z.1),
      (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z - 1, z.1),
      (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z, z.1)})

private theorem height_eq_of_transition (a b : ℤ)
    (hl : decide (a - 1 < b) = decide (a - 1 < a))
    (hh : decide (a < b) = decide (a < a)) : b = a := by
  have hlow : a - 1 < b := of_decide_eq_true (hl.trans (decide_eq_true (by omega)))
  have hhigh : ¬ a < b := of_decide_eq_false (hh.trans (by simp))
  omega

/-- Finite common-list and reference patch agreement determines the
actual pair of physical heights on every finite window. No displacement
cutoff, moment bound, pre-anchored list, or infinite charge identity is
a premise. This is the planar deterministic part of the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. -/
theorem hmsosPhysicalLocalLimit_physicalPatchAgreement
    (φ τ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (η : HmsosPlanarDefectConfiguration τ)
    (F : Finset Square)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ σ (hmsosPhysicalTransitionWindow φ σ F),
      τ.spin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ σ
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ σ F)) =
      hmsosPlanarMarkedObservation τ η
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ σ F))) :
    ∀ z ∈ F,
      hmsosReferencePhysicalHeight τ z = hmsosReferencePhysicalHeight φ z ∧
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin τ η) z =
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z := by
  let W := hmsosPhysicalTransitionWindow φ σ F
  have hspin := hmsosPhysicalLocalLimit_spinPatchAgreement φ τ σ η W href hq
  have hrefW (c : Cube) (hc : c ∈ W) : τ.spin c = φ.spin c :=
    href c (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
  intro z hz
  have hmem₁ : (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) ∈ W := by
    exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩
  have hmem₂ : (z.2, hmsosReferencePhysicalHeight φ z, z.1) ∈ W := by
    exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩
  have hmem₃ : (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z - 1, z.1) ∈ W := by
    exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩
  have hmem₄ : (z.2, hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z, z.1) ∈ W := by
    exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩
  constructor
  · have hl := hrefW _ hmem₁
    have hh := hrefW _ hmem₂
    rw [hmsosReferencePhysicalHeight_graph, hmsosReferencePhysicalHeight_graph] at hl hh
    exact height_eq_of_transition _ _ hl hh
  · have hl := hspin _ hmem₃
    have hh := hspin _ hmem₄
    rw [hmsosPlanarDecodedSpin_physicalGraph, hmsosPlanarDecodedSpin_physicalGraph] at hl hh
    exact height_eq_of_transition _ _ hl hh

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

### `hmsosReferenceDot_eq_of_transitionAgreement`

```lean
theorem hmsosReferenceDot_eq_of_transitionAgreement
    (φ τ : PlanarFootprintReference) (W : Finset Cube)
    (href : ∀ c ∈ hmsosReferenceTransitionCubes φ W, τ.spin c = φ.spin c) :
    hmsosSpinWindowTriangles τ W = hmsosSpinWindowTriangles φ W
```

### `hmsosPhysicalLocalLimit_spinPatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_spinPatchAgreement
    (φ τ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (η : HmsosPlanarDefectConfiguration τ)
    (W : Finset Cube)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ σ W, τ.spin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ σ (hmsosSpinWindowTriangles φ W) =
      hmsosPlanarMarkedObservation τ η (hmsosSpinWindowTriangles φ W)) :
    ∀ c ∈ W, hmsosPlanarDecodedSpin τ η c = hmsosPlanarDecodedSpin φ σ c
```

### `hmsosPhysicalLocalLimit_physicalPatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_physicalPatchAgreement
    (φ τ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (η : HmsosPlanarDefectConfiguration τ)
    (F : Finset Square)
    (href : ∀ c ∈ hmsosSpinPatchCertificate φ σ (hmsosPhysicalTransitionWindow φ σ F),
      τ.spin c = φ.spin c)
    (hq : hmsosPlanarMarkedObservation φ σ
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ σ F)) =
      hmsosPlanarMarkedObservation τ η
        (hmsosSpinWindowTriangles φ (hmsosPhysicalTransitionWindow φ σ F))) :
    ∀ z ∈ F,
      hmsosReferencePhysicalHeight τ z = hmsosReferencePhysicalHeight φ z ∧
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin τ η) z =
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z
```
-/
