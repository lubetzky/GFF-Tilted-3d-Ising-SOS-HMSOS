-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ReconstructionComponents
public import TiltedIsing.Impl.Sos.FiberPressureNode
public import TiltedIsing.Impl.Sos.CanonicalFermionsCompletion
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Actual decorated SOS component lists and their restricted law

The output keeps complete transverse supports and
spin changes, including the distinct intermediate reference of inner defects.
This module constructs the law; it does not assert the separate planar
identification or its common-lift invariance. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open Filter Topology TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance t108RestrictedHistoryKernelInstance1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Complete marks of one enlarged history component.
The spin functions record exactly where each constituent changes its own reference. -/
structure SosLocalHistoryComponent (n Θ₁ Θ₂ : ℕ+) where
  pattern : Finset (PeriodicTile n Θ₁ Θ₂)
  outer : Finset (Set (AxisSquareTorus n Θ₁ Θ₂ 0) × (Cube → Bool))
  inner : Finset (Set (AxisSquareTorus n Θ₁ Θ₂ 1) × (Cube → Bool))

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The entire enlarged union-pattern of a component, as a finite set. -/
def sosReconstructionPattern (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (sosEnlargedOverlapGraph B h).ConnectedComponent) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (Set.toFinite (sosEnlargedComponentUnion B h C)).toFinset

/-- Retain all outer and inner defects in an enlarged component, with
complete spin differences relative to the appropriate stage reference. -/
def sosLocalHistoryComponent (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (sosEnlargedOverlapGraph B h).ConnectedComponent) : SosLocalHistoryComponent n Θ₁ Θ₂ where
  pattern := sosReconstructionPattern B h C
  outer := (h.outerDefects.attach.filter (fun d => sosReconstructionComponent B h (.inl d) = C)).image
    (fun d => (d.val.support, fun c => decide (d.val.configuration c ≠ φ.val c)))
  inner := (h.innerDefects.attach.filter (fun d => sosReconstructionComponent B h (.inr d) = C)).image
    (fun d => (d.val.support, fun c => decide (d.val.configuration c ≠ h.intermediate c)))

/-- `R_A`: all enlarged component marks whose complete triangle pattern meets A.
The finite set representation retains no arbitrary ordering of the source list. -/
def sosLocalHistoryList (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Finset (SosLocalHistoryComponent n Θ₁ Θ₂) :=
  ((Set.toFinite {C : (sosEnlargedOverlapGraph B h).ConnectedComponent |
    ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h C))}).toFinset).image
      (sosLocalHistoryComponent B h)

/-- Disjoint enlarged patterns have disjoint triangle supports in the actual reference. -/
theorem sosReconstructionPattern_support_disjoint
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (sosEnlargedOverlapGraph B h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h C))
      (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h D)) := by
  have hsub (C) : sosReconstructionPattern B h C ⊆
      canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend := by
    intro q hq
    apply referenceTiles_subset_canonicalMatching
    have hq' : q ∈ sosEnlargedComponentUnion B h C := by simpa [sosReconstructionPattern] using hq
    obtain ⟨E, _, he⟩ := Set.mem_iUnion₂.mp hq'
    exact sosEnlargedComponentPattern_subset_reference B h E he
  apply (canonicalMatchingTiles_supportDisjoint_iff _ _ _ (hsub C) (hsub D)).mpr
  apply Finset.disjoint_left.mpr
  intro q hqC hqD
  exact Set.disjoint_left.mp (sosEnlargedComponentUnion_disjoint B h C D hne)
    (by simpa [sosReconstructionPattern] using hqC)
    (by simpa [sosReconstructionPattern] using hqD)

/-- At most |A| enlarged history components can meet A. -/
theorem sosLocalHistoryList_card_le
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : (sosLocalHistoryList B A h).card ≤ A.card := by
  let I := (Set.toFinite {C : (sosEnlargedOverlapGraph B h).ConnectedComponent |
    ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h C))}).toFinset
  have hex (C : ↥I) : ∃ v, v ∈ A ∧ v ∈ periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h C.val) := by
    apply Finset.not_disjoint_iff.mp
    simpa [I] using C.property
  let f : ↥I → ↥A := fun C => ⟨Classical.choose (hex C), (Classical.choose_spec (hex C)).1⟩
  have hi : Function.Injective f := by
    intro C D he
    apply Subtype.ext
    by_contra hne
    have hv : Classical.choose (hex C) = Classical.choose (hex D) := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (sosReconstructionPattern_support_disjoint B h C.val D.val hne)
      (Classical.choose_spec (hex C)).2 (hv.symm ▸ (Classical.choose_spec (hex D)).2)
  calc
    _ ≤ I.card := Finset.card_image_le
    _ ≤ A.card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi

/-- A history lies in the radius-truncated gas exactly when its entire
enlarged union lies in the allowed pattern window. -/
def SosHistoryInWindow (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Prop :=
  sosEnlargedHistoryUnion B h ⊆ (Ω : Set _)

/-- The restricted physical Boltzmann weight, before normalization. -/
def sosWindowHistoryWeight (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ENNReal :=
  if SosHistoryInWindow B Ω h then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- The uniform pressure threshold used only to type normalization of the restricted law. -/
def sosKernelTemperatureThreshold : ℝ :=
  Classical.choose (Classical.choose_spec sosFiberPressure_pressureBound)

/-- The restricted history partition is positive and finite, uniformly in
its window and reference. -/
theorem sosWindowHistoryWeight_normalizable
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosWindowHistoryWeight B Ω h) ≠ 0 ∧
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosWindowHistoryWeight B Ω h) ≠ ⊤ := by
  have hpressure := (Classical.choose_spec (Classical.choose_spec sosFiberPressure_pressureBound)).2
    β hβ n Θ₁ Θ₂ φ hφ
  refine ⟨?_, ?_⟩
  · have hi : SosHistoryInWindow B Ω (sosExpansionEmptyHistory φ hφ) := by
      intro q hq
      obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hq
      haveI : IsEmpty (HistoryDefect (sosExpansionEmptyHistory φ hφ)) := by
        unfold HistoryDefect HistoryOuterDefect HistoryInnerDefect
        simp only [sosExpansionEmptyHistory]
        refine ⟨fun d => ?_⟩
        rcases d with a | g
        · exact Finset.notMem_empty _ a.property
        · exact Finset.notMem_empty _ g.property
      obtain ⟨d, _⟩ := C.nonempty_supp
      exact isEmptyElim d
    have he : sosWindowHistoryWeight B Ω (sosExpansionEmptyHistory φ hφ) = 1 := by
      rw [sosWindowHistoryWeight, if_pos hi]
      simp [sosExpansionEmptyHistory, twoStepHistory.excess]
    have hl := ENNReal.le_tsum (f := sosWindowHistoryWeight (φ := φ) (hφ := hφ) B Ω)
      (sosExpansionEmptyHistory φ hφ)
    rw [he] at hl
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hl)
  · apply ne_top_of_le_ne_top (ne_of_lt (hpressure.2.trans_lt ENNReal.ofReal_lt_top))
    apply ENNReal.tsum_le_tsum
    intro h
    unfold sosWindowHistoryWeight
    split_ifs <;> simp

/-- The actual restricted decorated-history gas, with no finiteness premise. -/
def sosWindowHistoryPMF (hβ : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) :
    PMF (twoStepHistory n Θ₁ Θ₂ φ hφ) :=
  PMF.normalize (sosWindowHistoryWeight B Ω)
    (sosWindowHistoryWeight_normalizable hβ B Ω).1
    (sosWindowHistoryWeight_normalizable hβ B Ω).2

/-- The law of complete enlarged component lists under the window-restricted gas.
A geometric ball is specified by taking Ω to be its contained lozenges. -/
def sosRestrictedHistoryKernel (hβ : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) :
    PMF (Finset (SosLocalHistoryComponent n Θ₁ Θ₂)) :=
  (sosWindowHistoryPMF (φ := φ) (hφ := hφ) hβ B Ω).map (sosLocalHistoryList B A)

end
end TiltedIsing.Impl.Sos
end

/-!
## `partial sec:sos-physical-limit#def-restricted-kernel`

All statements are verbatim in the module namespace and section context.

```lean
structure SosLocalHistoryComponent (n Θ₁ Θ₂ : ℕ+)
```

```lean
def sosReconstructionPattern (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (sosEnlargedOverlapGraph B h).ConnectedComponent): Finset (PeriodicTile n Θ₁ Θ₂)
```

```lean
def sosLocalHistoryComponent (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (sosEnlargedOverlapGraph B h).ConnectedComponent): SosLocalHistoryComponent n Θ₁ Θ₂
```

```lean
def sosLocalHistoryList (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A: Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ): Finset (SosLocalHistoryComponent n Θ₁ Θ₂)
```

```lean
theorem sosReconstructionPattern_support_disjoint
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C D: (sosEnlargedOverlapGraph B h).ConnectedComponent) (hne: C ≠ D):
 Disjoint (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h C))
 (periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h D))
```

```lean
theorem sosLocalHistoryList_card_le
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A: Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ): (sosLocalHistoryList B A h).card ≤ A.card
```

```lean
def SosHistoryInWindow (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) (h: twoStepHistory n Θ₁ Θ₂ φ hφ): Prop
```

```lean
def sosWindowHistoryWeight (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) (h: twoStepHistory n Θ₁ Θ₂ φ hφ): ENNReal
```

```lean
def sosKernelTemperatureThreshold: ℝ
```

```lean
theorem sosWindowHistoryWeight_normalizable
 (hβ : sosKernelTemperatureThreshold ≤ β)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)):
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, sosWindowHistoryWeight B Ω h) ≠ 0 ∧
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, sosWindowHistoryWeight B Ω h) ≠ ⊤
```

```lean
def sosWindowHistoryPMF (hβ : sosKernelTemperatureThreshold ≤ β)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)):
 PMF (twoStepHistory n Θ₁ Θ₂ φ hφ)
```

```lean
def sosRestrictedHistoryKernel (hβ : sosKernelTemperatureThreshold ≤ β)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A: Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)):
 PMF (Finset (SosLocalHistoryComponent n Θ₁ Θ₂))
```

* This is the actual finite-period carrier and normalized restricted law, not a claim of the complete source node.
* Every `SosLocalHistoryComponent` retains its entire enlarged pattern, all outer supports/spin changes on φ, and all inner supports/spin changes on the intermediate surface.
* `sosLocalHistoryList B A h` includes precisely the components whose triangle supports meet A; no ordering or repeated component label is added.
* The component-count theorem gives at most |A| marks using actual disjoint triangle supports.
* `SosHistoryInWindow` tests the entire enlarged union; taking Ω to be lozenges contained in B(o,r) is the source radius restriction.
* The absolute threshold certificate `hβ` types the large-temperature normalization. The positive finite partition is proved from the empty history and the uniform pressure bound; no summability ingredient is assumed.
* `sosRestrictedHistoryKernel` is exactly the image PMF of the complete mark list under the normalized restricted physical history gas.
* Common-lift invariance, dependence on a finite tiling neighborhood, and equality with the planar marked law are not asserted by these construction helpers.
-/
