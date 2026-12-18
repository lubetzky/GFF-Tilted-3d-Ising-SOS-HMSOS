-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalKernel
public import TiltedIsing.Impl.Sos.PlanarHistoryContributingPeriodic
public import TiltedIsing.Impl.Sos.PeriodicHistoryDecoratedCollections

/-! # Entire decorated gas comparison in a common embedded chart.
Every periodic component retains its complete actual
history; its planar mark is obtained by the proved inverse history lift.
The equivalence transports all compatible collections at once. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance kernelComparisonTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual periodic restricted gas indexed by its embedded planar
pattern supports. Every index carries its entire connected periodic history. -/
abbrev SosPeriodicLiftedWindowHistory {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Ω : Finset (HexVertex × HexVertex)) :=
  Σ F : ↥(sosPlanarWindowCollections Ω), ∀ P : ↥F.1,
    SosPeriodicContributingHistory B φ hφ (P.1.image (projectPeriodicTile n Θ₁ Θ₂))

/-- Literal product of all actual connected periodic history weights. -/
def sosPeriodicLiftedWindowWeight {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Ω : Finset (HexVertex × HexVertex)) (d : SosPeriodicLiftedWindowHistory B φ hφ Ω) : ENNReal :=
  ∏ P : ↥d.1.1, ENNReal.ofReal (Real.exp (-β * (d.2 P).1.excess))

namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6*(r+historyRadius β+10) < (n : ℝ))

/-- Lift/copy equivalence for all complete compatible marked collections.
The same chart and period map are used for every member of every collection. -/
def windowCollectionEquiv :
    SosPlanarWindowHistory (planarHistory_reference φ hφ) β Ω ≃
      SosPeriodicLiftedWindowHistory B φ hφ Ω :=
  Equiv.sigmaCongrRight fun F => Equiv.piCongrRight fun P =>
    G.contributingEquiv φ hφ β B P.1
      (fun _ hx => hΩ ((sosPlanarWindowCollection_member Ω F P).1 hx))
      (fun q hq => hbox q ⟨hq.1, (sosPlanarWindowCollection_member Ω F P).1 hq.2⟩)
      B.historyLength_gt_one B.radiusLower center r
      (fun a ha => hb a ((sosPlanarWindowCollection_member Ω F P).1 ha)) hn

/-- Both stage energies, hence the complete weight, are preserved in
all finite compatible collections before any internal sum or marking. -/
theorem windowCollectionEquiv_weight
    (d : SosPlanarWindowHistory (planarHistory_reference φ hφ) β Ω) :
    sosPlanarWindowWeight (planarHistory_reference φ hφ) β Ω d =
      sosPeriodicLiftedWindowWeight B φ hφ Ω (G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hn d) := by
  apply Finset.prod_congr rfl
  intro P _
  have hd := G.contributingEquiv_data φ hφ β B P.1
    (fun _ hx => hΩ ((sosPlanarWindowCollection_member Ω d.1 P).1 hx))
    (fun q hq => hbox q ⟨hq.1, (sosPlanarWindowCollection_member Ω d.1 P).1 hq.2⟩)
    B.historyLength_gt_one B.radiusLower center r
    (fun a ha => hb a ((sosPlanarWindowCollection_member Ω d.1 P).1 ha)) hn (d.2 P)
  have h1 := hd.1
  have h2 := hd.2.1
  push_cast at h1 h2
  exact congrArg₂ (fun a b : ℝ => ENNReal.ofReal (Real.exp (-β * (a+b)))) h1 h2

include G hΩ hbox hb hn in
/-- Positivity and finiteness of the actual periodic decorated gas are
proved by the complete weight-preserving planar equivalence. -/
theorem windowWeight_normalizable (hβ : sosPlanarKernelThreshold ≤ β) :
    (∑' d : SosPeriodicLiftedWindowHistory B φ hφ Ω, sosPeriodicLiftedWindowWeight B φ hφ Ω d) ≠ 0 ∧
    (∑' d : SosPeriodicLiftedWindowHistory B φ hφ Ω, sosPeriodicLiftedWindowWeight B φ hφ Ω d) ≠ ⊤ := by
  have he : (∑' d : SosPeriodicLiftedWindowHistory B φ hφ Ω, sosPeriodicLiftedWindowWeight B φ hφ Ω d) =
      ∑' d : SosPlanarWindowHistory (planarHistory_reference φ hφ) β Ω,
        sosPlanarWindowWeight (planarHistory_reference φ hφ) β Ω d := by
    rw [← (G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hn).tsum_eq]
    exact tsum_congr fun d => (G.windowCollectionEquiv_weight φ hφ B Ω hΩ hbox center r hb hn d).symm
  rw [he]
  exact sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B (planarHistory_reference φ hφ) Ω hΩ

/-- The normalized actual periodic decorated gas in the shared chart. -/
def periodicWindowPMF (hβ : sosPlanarKernelThreshold ≤ β) : PMF (SosPeriodicLiftedWindowHistory B φ hφ Ω) :=
  PMF.normalize (sosPeriodicLiftedWindowWeight B φ hφ Ω)
    (G.windowWeight_normalizable φ hφ B Ω hΩ hbox center r hb hn hβ).1
    (G.windowWeight_normalizable φ hφ B Ω hΩ hbox center r hb hn hβ).2

/-- The periodic kernel with complete component marks lifted into the
single shared planar carrier. The full intermediate fields are retained. -/
def periodicRestrictedKernel (hβ : sosPlanarKernelThreshold ≤ β) (A : Finset HexVertex) :
    PMF (Finset (SosPlanarWindowComponent β Ω ⟨planarHistory_reference φ hφ, hΩ⟩)) :=
  (G.periodicWindowPMF φ hφ B Ω hΩ hbox center r hb hn hβ).map fun d =>
    sosPlanarWindowComponentList β Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A
      (sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower Ω hΩ
        ⟨planarHistory_reference φ hφ, hΩ⟩
        ((G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hn).symm d))

/-- Complete marked-law equality, not merely equality of partition sums.
Every geometric condition is supplied by the common chart constructor. -/
theorem periodicRestrictedKernel_eq_planar (hβ : sosPlanarKernelThreshold ≤ β) (A : Finset HexVertex) :
    G.periodicRestrictedKernel φ hφ B Ω hΩ hbox center r hb hn hβ A =
      sosPlanarRestrictedKernel hβ n Θ₁ Θ₂ B Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A := by
  rw [← sosPlanarRestrictedKernel_reference_independent hβ n Θ₁ Θ₂ B
    (planarHistory_reference φ hφ) Ω hΩ ⟨planarHistory_reference φ hφ, hΩ⟩ A]
  symm
  apply sosNormalizedMarkedLaw_eq_of_transport (G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hn)
    _ _ (G.windowCollectionEquiv_weight φ hφ B Ω hΩ hbox center r hb hn)
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B (planarHistory_reference φ hφ) Ω hΩ).1
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B (planarHistory_reference φ hφ) Ω hΩ).2
    (G.windowWeight_normalizable φ hφ B Ω hΩ hbox center r hb hn hβ).1
    (G.windowWeight_normalizable φ hφ B Ω hΩ hbox center r hb hn hβ).2
  intro d
  simp only [Equiv.symm_apply_apply]

end PlanarHistoryBoxCopyGeometry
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
variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {L U: Fin 3 → ℤ}
 (G: PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.1)
 (hbox: ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6*(r+historyRadius β+10) < (n: ℝ))
```

### `SosPeriodicLiftedWindowHistory`

```lean
abbrev SosPeriodicLiftedWindowHistory {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Ω : Finset (HexVertex × HexVertex))
```

### `sosPeriodicLiftedWindowWeight`

```lean
def sosPeriodicLiftedWindowWeight {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Ω : Finset (HexVertex × HexVertex)) (d: SosPeriodicLiftedWindowHistory B φ hφ Ω): ENNReal
```

### `windowCollectionEquiv`

```lean
def windowCollectionEquiv:
 SosPlanarWindowHistory (planarHistory_reference φ hφ) β Ω ≃
 SosPeriodicLiftedWindowHistory B φ hφ Ω
```

### `windowCollectionEquiv_weight`

```lean
theorem windowCollectionEquiv_weight
 (d: SosPlanarWindowHistory (planarHistory_reference φ hφ) β Ω):
 sosPlanarWindowWeight (planarHistory_reference φ hφ) β Ω d =
 sosPeriodicLiftedWindowWeight B φ hφ Ω (G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hn d)
```

### `windowWeight_normalizable`

```lean
theorem windowWeight_normalizable (hβ : sosPlanarKernelThreshold ≤ β):
 (∑' d: SosPeriodicLiftedWindowHistory B φ hφ Ω, sosPeriodicLiftedWindowWeight B φ hφ Ω d) ≠ 0 ∧
 (∑' d: SosPeriodicLiftedWindowHistory B φ hφ Ω, sosPeriodicLiftedWindowWeight B φ hφ Ω d) ≠ ⊤
```

### `periodicWindowPMF`

```lean
def periodicWindowPMF (hβ : sosPlanarKernelThreshold ≤ β): PMF (SosPeriodicLiftedWindowHistory B φ hφ Ω)
```

### `periodicRestrictedKernel`

```lean
def periodicRestrictedKernel (hβ : sosPlanarKernelThreshold ≤ β) (A: Finset HexVertex):
 PMF (Finset (SosPlanarWindowComponent β Ω ⟨planarHistory_reference φ hφ, hΩ⟩))
```

### `periodicRestrictedKernel_eq_planar`

```lean
theorem periodicRestrictedKernel_eq_planar (hβ : sosPlanarKernelThreshold ≤ β) (A: Finset HexVertex):
 G.periodicRestrictedKernel φ hφ B Ω hΩ hbox center r hb hn hβ A =
 sosPlanarRestrictedKernel hβ n Θ₁ Θ₂ B Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
