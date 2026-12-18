-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMarks
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowSpins
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintPaths

/-! # Exact finite-volume decoding at reference dots

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The actual quotient fiber and the actual
footprint-selected list determine every queried spin, on any transverse
sheet containing its sorting column. Whole sorting columns are retained;
there is no height cutoff or small-defect assumption in these identities.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
noncomputable local instance finiteVolumeSitesDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
private theorem component_cover (Q : FiniteTransverseQuotient)
    (U : Finset (TransverseQuotientSites Q)) (x : TransverseQuotientSites Q) (hx : x ∈ U) :
    ∃ D ∈ quotientSupportComponentFamily Q U, x ∈ D := by
  let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩
  refine ⟨quotientSupportComponentFinset Q U c, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  · simp only [quotientSupportComponentFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨⟨x, hx⟩, rfl, rfl⟩

/-- Every changed cube belongs to a present connected quotient component,
including wrapping or whole-torus components. -/
theorem hmsosPeriodicChangedCube_component {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (c : Cube) (hc : σ.val c ≠ sosSpin φ.quotientHeight.val c) :
    ∃ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ),
      (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D := by
  apply component_cover
  have hdiff : squareOfCube c ∈ PlaneDiffSupport σ.val φ.quotientHeight.val := by
    intro he
    apply hc
    have hh := congrFun he c.2.2
    exact hh
  rw [quotientFiberDefectSupport_lift] at hdiff
  exact hdiff

/-- The dot over any sorting column in a component projects to a tile
in that component's complete footprint. -/
theorem hmsosPeriodicReferenceDot_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : Square)
    (hx : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈
      periodicFootprintPattern φ D := by
  rw [← Finset.mem_coe, periodicFootprintPattern_coe]
  refine ⟨φ.dot x, ?_, rfl⟩
  exact footprintDot_mem φ D x
    (mem_periodicFootprintNeighborhood_of_near D x x hx (by simp) (by simp))

/-- A queried changed cube occurs in the complete embedded finite list
as soon as the observation contains its reference dot. This is the
finite-volume counterpart of `hmsosSpinWindow_mark_mem`. -/
theorem hmsosPeriodicChangedCube_mem_list {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) (c : Cube)
    (hS : squareOfCube c ∈ S)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A)
    (hc : σ.val c ≠ sosSpin φ.quotientHeight.val c) :
    ∃ d ∈ hmsosEmbeddedPeriodicList φ σ A S, c ∈ d.2 := by
  obtain ⟨D, hD, hcD⟩ := hmsosPeriodicChangedCube_component φ σ c hc
  refine ⟨hmsosEmbeddedPeriodicMark φ σ D S, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨D, Finset.mem_filter.mpr ⟨hD, ?_⟩, rfl⟩
    exact ⟨_, hmsosPeriodicReferenceDot_mem φ D _ hcD, Or.inl hA⟩
  · simp only [hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨hS, by
      simp only [hmsosIsolatedSpinChange, Finset.mem_coe]
      split_ifs with hm
      · exact decide_eq_true hc
      · exact (hm hcD).elim⟩

/-- Any change in the actual embedded list is a genuine fiber spin
change. This excludes spurious changes without a compatibility premise. -/
theorem hmsosEmbeddedPeriodicList_changedCube {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square)
    (d : HmsosPlanarDefectMark) (hd : d ∈ hmsosEmbeddedPeriodicList φ σ A S)
    (c : Cube) (hc : c ∈ d.2) : σ.val c ≠ sosSpin φ.quotientHeight.val c := by
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hd
  have hm : hmsosIsolatedSpinChange φ σ D c = true :=
    ((Set.Finite.mem_toFinset _).mp hc).2
  unfold hmsosIsolatedSpinChange at hm
  split_ifs at hm
  exact of_decide_eq_true hm

/-- Exact spin decoding from the actual finite-volume list on every
queried sorting column. No embedding or nonwrapping premise is needed
for this identity; embedding is needed only to identify a common mark
with a complete planar mark. -/
theorem hmsosPhysicalLocalLimit_finiteVolumeSpinDecode {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) (c : Cube)
    (hS : squareOfCube c ∈ S)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A) :
    σ.val c = hmsosFiniteListSpin (sosSpin φ.quotientHeight.val)
      (hmsosEmbeddedPeriodicList φ σ A S) c := by
  by_cases hc : σ.val c = sosSpin φ.quotientHeight.val c
  · have hn : ¬ ∃ d ∈ hmsosEmbeddedPeriodicList φ σ A S, c ∈ d.2 := by
      rintro ⟨d, hd, hcd⟩
      exact hmsosEmbeddedPeriodicList_changedCube φ σ A S d hd c hcd hc
    simp [hmsosFiniteListSpin, hn, hc]
  · obtain ⟨d, hd, hcd⟩ := hmsosPeriodicChangedCube_mem_list φ σ A S c hS hA hc
    have hh : ∃ d ∈ hmsosEmbeddedPeriodicList φ σ A S, c ∈ d.2 := ⟨d, hd, hcd⟩
    simp only [hmsosFiniteListSpin, hh, ↓reduceIte]
    cases hs : σ.val c <;> cases hr : sosSpin φ.quotientHeight.val c <;> simp_all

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

### `hmsosPeriodicChangedCube_component`

```lean
theorem hmsosPeriodicChangedCube_component {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (c : Cube) (hc : σ.val c ≠ sosSpin φ.quotientHeight.val c) :
    ∃ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ),
      (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
```

### `hmsosPeriodicReferenceDot_mem`

```lean
theorem hmsosPeriodicReferenceDot_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : Square)
    (hx : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈
      periodicFootprintPattern φ D
```

### `hmsosPeriodicChangedCube_mem_list`

```lean
theorem hmsosPeriodicChangedCube_mem_list {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) (c : Cube)
    (hS : squareOfCube c ∈ S)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A)
    (hc : σ.val c ≠ sosSpin φ.quotientHeight.val c) :
    ∃ d ∈ hmsosEmbeddedPeriodicList φ σ A S, c ∈ d.2
```

### `hmsosEmbeddedPeriodicList_changedCube`

```lean
theorem hmsosEmbeddedPeriodicList_changedCube {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square)
    (d : HmsosPlanarDefectMark) (hd : d ∈ hmsosEmbeddedPeriodicList φ σ A S)
    (c : Cube) (hc : c ∈ d.2) : σ.val c ≠ sosSpin φ.quotientHeight.val c
```

### `hmsosPhysicalLocalLimit_finiteVolumeSpinDecode`

```lean
theorem hmsosPhysicalLocalLimit_finiteVolumeSpinDecode {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) (c : Cube)
    (hS : squareOfCube c ∈ S)
    (hA : (projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.dot (squareOfCube c)))).1 ∈ A) :
    σ.val c = hmsosFiniteListSpin (sosSpin φ.quotientHeight.val)
      (hmsosEmbeddedPeriodicList φ σ A S) c
```
-/
