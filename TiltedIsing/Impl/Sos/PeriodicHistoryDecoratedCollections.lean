-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryContributingPeriodic
public import TiltedIsing.Impl.Sos.MixedEnvelopesExpansionNode

/-! # Complete periodic SOS histories as decorated collections
the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]. The decoration of each enlarged
pattern is an actual connected two-stage history, not its scalar activity. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance periodicDecorationTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance periodicDecorationAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The actual connected periodic history is exactly its finite family
of actual base atoms, with the same prescribed enlarged union. -/
def sosPeriodicContributingHistory_atomEquiv (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    SosPeriodicContributingHistory B φ hφ P ≃
      EnlargedGas.SummandFiber (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
        (sosBaseAtomPattern (φ := φ) (hφ := hφ) B) P where
  toFun h := ⟨(sosHistory_baseAtomEquiv h.1).1, by
    have ht := (sosEnlargedSummandIncluded_iff_atoms B h.1 P).mp h.2
    exact ⟨⟨ht.1, (sosHistory_baseAtomEquiv h.1).2, ht.2.1⟩, ht.2.2⟩⟩
  invFun a := ⟨sosHistory_baseAtomEquiv.symm ⟨a.1, a.2.1.2.1⟩, by
    apply (sosEnlargedSummandIncluded_iff_atoms B _ P).mpr
    rw [sosHistory_baseAtomEquiv.apply_symm_apply]
    exact ⟨a.2.1.1, a.2.1.2.2, a.2.2⟩⟩
  left_inv h := Subtype.ext (sosHistory_baseAtomEquiv.symm_apply_apply h.1)
  right_inv a := by
    apply Subtype.ext
    change (sosHistory_baseAtomEquiv (sosHistory_baseAtomEquiv.symm ⟨a.1, a.2.1.2.1⟩)).1 = a.1
    rw [sosHistory_baseAtomEquiv.apply_symm_apply]

/-- The connected decoration has its complete physical Boltzmann weight. -/
theorem sosPeriodicContributingHistory_atomEquiv_weight
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (h : SosPeriodicContributingHistory B φ hφ P) :
    ENNReal.ofReal (Real.exp (-β * h.1.excess)) =
      ∏ a ∈ (sosPeriodicContributingHistory_atomEquiv B P h).1,
        ENNReal.ofReal (Real.exp (-β * a.1.excess)) :=
  sosHistory_baseAtomEquiv_weight β h.1

/-- Complete independent decorations of every enlarged pattern. -/
abbrev SosPeriodicDecoratedCollection (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :=
  Σ G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
    ∀ P : ↥G.1, SosPeriodicContributingHistory B φ hφ P.1

/-- The gas's atom decorations are equivalently complete physical component histories. -/
def sosPeriodicDecoration_atomEquiv (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    SosPeriodicDecoratedCollection B φ hφ ≃
      EnlargedGas.PatternDecoration (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
        (sosBaseAtomPattern (φ := φ) (hφ := hφ) B) :=
  Equiv.sigmaCongrRight fun G => Equiv.piCongrRight fun P =>
    sosPeriodicContributingHistory_atomEquiv B P.1

/-- Complete source history decomposition and independent insertion inverse.
Each component retains both unordered families and its intermediate field. -/
def sosHistory_decoratedCollectionEquiv (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃ SosPeriodicDecoratedCollection B φ hφ :=
  (sosHistoryEnlargedEquiv B).trans (sosPeriodicDecoration_atomEquiv B).symm

/-- Product weight of a complete physical decorated collection. -/
def sosPeriodicDecoratedCollectionWeight (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (d : SosPeriodicDecoratedCollection B φ hφ) : ENNReal :=
  ∏ P : ↥d.1.1, ENNReal.ofReal (Real.exp (-β * (d.2 P).1.excess))

/-- The decomposition preserves weights before summing internal histories. -/
theorem sosHistory_decoratedCollectionEquiv_weight (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ENNReal.ofReal (Real.exp (-β * h.excess)) =
      sosPeriodicDecoratedCollectionWeight B (sosHistory_decoratedCollectionEquiv B h) := by
  let w : SosEnlargedBaseAtom φ hφ → ENNReal := fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))
  have hw := EnlargedGas.gasEquiv_weight (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
    (sosBaseAtomPattern (φ := φ) (hφ := hφ) B) (sosBaseAtomPattern_nonempty B)
    (fun a => sosEnlargedComponentPattern_contains B a.1 _) w (sosHistory_baseAtomEquiv h)
  let d := sosHistory_decoratedCollectionEquiv B h
  have hd : sosPeriodicDecoration_atomEquiv B d = sosHistoryEnlargedEquiv B h :=
    (sosPeriodicDecoration_atomEquiv B).apply_symm_apply _
  have hprod := congrArg (fun z : EnlargedGas.PatternDecoration
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) B) =>
      ∏ P : ↥z.1.1, ∏ a ∈ (z.2 P).1, w a) hd
  calc
    _ = ∏ a ∈ (sosHistory_baseAtomEquiv h).1, w a := sosHistory_baseAtomEquiv_weight β h
    _ = _ := hw
    _ = ∏ P : ↥d.1.1, ∏ a ∈ (sosPeriodicContributingHistory_atomEquiv B P.1 (d.2 P)).1, w a := hprod.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro P _
      exact (sosPeriodicContributingHistory_atomEquiv_weight B P.1 (d.2 P)).symm

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

Section variables, verbatim:
```lean
variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
```

### `sosPeriodicContributingHistory_atomEquiv`

```lean
def sosPeriodicContributingHistory_atomEquiv (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 SosPeriodicContributingHistory B φ hφ P ≃
 EnlargedGas.SummandFiber (sosBaseAtomFootprint (φ
```

### `sosPeriodicContributingHistory_atomEquiv_weight`

```lean
theorem sosPeriodicContributingHistory_atomEquiv_weight
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (h: SosPeriodicContributingHistory B φ hφ P):
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) =
 ∏ a ∈ (sosPeriodicContributingHistory_atomEquiv B P h).1,
 ENNReal.ofReal (Real.exp (-β * a.1.excess))
```

### `SosPeriodicDecoratedCollection`

```lean
abbrev SosPeriodicDecoratedCollection (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
```

### `sosPeriodicDecoration_atomEquiv`

```lean
def sosPeriodicDecoration_atomEquiv (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β):
 SosPeriodicDecoratedCollection B φ hφ ≃
 EnlargedGas.PatternDecoration (sosBaseAtomFootprint (φ
```

### `sosHistory_decoratedCollectionEquiv`

```lean
def sosHistory_decoratedCollectionEquiv (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β):
 twoStepHistory n Θ₁ Θ₂ φ hφ ≃ SosPeriodicDecoratedCollection B φ hφ
```

### `sosPeriodicDecoratedCollectionWeight`

```lean
def sosPeriodicDecoratedCollectionWeight (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (d: SosPeriodicDecoratedCollection B φ hφ): ENNReal
```

### `sosHistory_decoratedCollectionEquiv_weight`

```lean
theorem sosHistory_decoratedCollectionEquiv_weight (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ):
 ENNReal.ofReal (Real.exp (-β * h.excess)) =
 sosPeriodicDecoratedCollectionWeight B (sosHistory_decoratedCollectionEquiv B h)
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
