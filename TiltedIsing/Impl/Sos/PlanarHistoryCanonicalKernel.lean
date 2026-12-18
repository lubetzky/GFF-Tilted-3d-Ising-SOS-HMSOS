-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryWindowGas
public import TiltedIsing.Impl.Sos.RestrictedHistoryKernelTransport

/-! # Intrinsic finite planar component kernel.
A single containing planar reference is selected for
Ω; the whole decorated gas is transported, with every actual component
history retained. The selected reference is not a counting label. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite tiling patch has a single auxiliary containing reference. -/
def sosPlanarWindowReference (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) : PlanarFootprintReference :=
  Classical.choose hΩ

/-- Complete component marks in a shared chosen planar lift. Each mark
retains both defect families, their intermediate reference, and spin changes. -/
abbrev SosPlanarWindowComponent (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) :=
  Σ P : Finset (HexVertex × HexVertex), SosPlanarContributingHistory (sosPlanarWindowReference Ω hΩ) β P

/-- Whole collection transport to the chosen common containing reference.
The index set of compatible connected patterns is unchanged. -/
def sosPlanarWindowCanonicalEquiv (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
    (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling) :
    SosPlanarWindowHistory φ β Ω ≃ SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω :=
  Equiv.sigmaCongrRight fun F => Equiv.piCongrRight fun P =>
    planarHistory_contributingReferenceEquiv_of_radius φ (sosPlanarWindowReference Ω hΩ) β hR P.1
      (fun _ hx => hφ ((sosPlanarWindowCollection_member Ω F P).1 hx))
      (fun _ hx => Classical.choose_spec hΩ ((sosPlanarWindowCollection_member Ω F P).1 hx))
      (sosPlanarWindowCollection_member Ω F P).2

/-- Actual component weights are preserved before normalization or marking. -/
theorem sosPlanarWindowCanonicalEquiv_weight (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
    (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling)
    (d : SosPlanarWindowHistory φ β Ω) :
    sosPlanarWindowWeight φ β Ω d = sosPlanarWindowWeight (sosPlanarWindowReference Ω hΩ) β Ω
      (sosPlanarWindowCanonicalEquiv φ β hR Ω hφ hΩ d) := by
  apply Finset.prod_congr rfl
  intro P _
  have hd := planarHistory_contributingReferenceEquiv_data_of_radius φ (sosPlanarWindowReference Ω hΩ)
    β hR P.1
    (fun _ hx => hφ ((sosPlanarWindowCollection_member Ω d.1 P).1 hx))
    (fun _ hx => Classical.choose_spec hΩ ((sosPlanarWindowCollection_member Ω d.1 P).1 hx))
    (sosPlanarWindowCollection_member Ω d.1 P).2 (d.2 P)
  exact (congrArg₂ (fun a b : ℝ => ENNReal.ofReal (Real.exp (-β * (a+b)))) hd.1 hd.2.1).symm

/-- Retain precisely the complete enlarged components meeting the observation set. -/
def sosPlanarWindowComponentList (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A : Finset HexVertex)
    (d : SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω) :
    Finset (SosPlanarWindowComponent β Ω hΩ) :=
  (Finset.univ.filter (fun P : ↥d.1.1 => ¬ Disjoint A (triangleSupport P.1))).image
    (fun P => ⟨P.1, d.2 P⟩)

/-- At most |A| complete enlarged components can meet A. -/
theorem sosPlanarWindowComponentList_card_le (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A : Finset HexVertex)
    (d : SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω) :
    (sosPlanarWindowComponentList β Ω hΩ A d).card ≤ A.card := by
  let I := Finset.univ.filter (fun P : ↥d.1.1 => ¬ Disjoint A (triangleSupport P.1))
  have hex (P : ↥I) : ∃ v, v ∈ A ∧ v ∈ triangleSupport P.1.1 := by
    apply Finset.not_disjoint_iff.mp
    exact (Finset.mem_filter.mp P.2).2
  let f : ↥I → ↥A := fun P => ⟨Classical.choose (hex P), (Classical.choose_spec (hex P)).1⟩
  have hi : Function.Injective f := by
    intro P Q he
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    have hdis := (Finset.mem_filter.mp d.1.2).2.2 P.1.2 Q.1.2 hne
    have hv : Classical.choose (hex P) = Classical.choose (hex Q) := congrArg Subtype.val he
    exact Finset.disjoint_left.mp hdis (Classical.choose_spec (hex P)).2
      (hv.symm ▸ (Classical.choose_spec (hex Q)).2)
  calc
    _ ≤ I.card := Finset.card_image_le
    _ ≤ A.card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi

/-- The intrinsic planar restricted kernel is the law of complete local
component lists, in a shared finite planar carrier determined by Ω. -/
def sosPlanarRestrictedKernel {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A : Finset HexVertex) :
    PMF (Finset (SosPlanarWindowComponent β Ω hΩ)) :=
  (sosPlanarWindowPMF hβ n Θ₁ Θ₂ B (sosPlanarWindowReference Ω hΩ) Ω (Classical.choose_spec hΩ)).map
    (sosPlanarWindowComponentList β Ω hΩ A)

/-- Any containing reference computes the same complete marked planar law.
Thus the kernel depends only on the local tiling patch, with no supplied
transport or coefficient-equality premise. -/
theorem sosPlanarRestrictedKernel_reference_independent {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
    (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling) (A : Finset HexVertex) :
    (sosPlanarWindowPMF hβ n Θ₁ Θ₂ B φ Ω hφ).map
      (fun d => sosPlanarWindowComponentList β Ω hΩ A (sosPlanarWindowCanonicalEquiv φ β B.radiusLower Ω hφ hΩ d)) =
      sosPlanarRestrictedKernel hβ n Θ₁ Θ₂ B Ω hΩ A := by
  exact sosNormalizedMarkedLaw_eq_of_transport (sosPlanarWindowCanonicalEquiv φ β B.radiusLower Ω hφ hΩ)
    _ _ (sosPlanarWindowCanonicalEquiv_weight φ β B.radiusLower Ω hφ hΩ)
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B φ Ω hφ).1
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B φ Ω hφ).2
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B _ Ω (Classical.choose_spec hΩ)).1
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B _ Ω (Classical.choose_spec hΩ)).2
    _ _ (fun _ => rfl)

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosPlanarWindowReference`

```lean
def sosPlanarWindowReference (Ω : Finset (HexVertex × HexVertex))
 (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling): PlanarFootprintReference
```

### `SosPlanarWindowComponent`

```lean
abbrev SosPlanarWindowComponent (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
```

### `sosPlanarWindowCanonicalEquiv`

```lean
def sosPlanarWindowCanonicalEquiv (φ : PlanarFootprintReference) (β : ℝ)
 (hR: 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
 (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling):
 SosPlanarWindowHistory φ β Ω ≃ SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω
```

### `sosPlanarWindowCanonicalEquiv_weight`

```lean
theorem sosPlanarWindowCanonicalEquiv_weight (φ : PlanarFootprintReference) (β : ℝ)
 (hR: 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
 (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling)
 (d: SosPlanarWindowHistory φ β Ω):
 sosPlanarWindowWeight φ β Ω d = sosPlanarWindowWeight (sosPlanarWindowReference Ω hΩ) β Ω
 (sosPlanarWindowCanonicalEquiv φ β hR Ω hφ hΩ d)
```

### `sosPlanarWindowComponentList`

```lean
def sosPlanarWindowComponentList (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A: Finset HexVertex)
 (d: SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω):
 Finset (SosPlanarWindowComponent β Ω hΩ)
```

### `sosPlanarWindowComponentList_card_le`

```lean
theorem sosPlanarWindowComponentList_card_le (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A: Finset HexVertex)
 (d: SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω):
 (sosPlanarWindowComponentList β Ω hΩ A d).card ≤ A.card
```

### `sosPlanarRestrictedKernel`

```lean
def sosPlanarRestrictedKernel {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (Ω : Finset (HexVertex × HexVertex))
 (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling) (A: Finset HexVertex):
 PMF (Finset (SosPlanarWindowComponent β Ω hΩ))
```

### `sosPlanarRestrictedKernel_reference_independent`

```lean
theorem sosPlanarRestrictedKernel_reference_independent {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hφ : (Ω : Set _) ⊆ φ.tiling)
 (hΩ : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling) (A: Finset HexVertex):
 (sosPlanarWindowPMF hβ n Θ₁ Θ₂ B φ Ω hφ).map
 (fun d => sosPlanarWindowComponentList β Ω hΩ A (sosPlanarWindowCanonicalEquiv φ β B.radiusLower Ω hφ hΩ d)) =
 sosPlanarRestrictedKernel hβ n Θ₁ Θ₂ B Ω hΩ A
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
