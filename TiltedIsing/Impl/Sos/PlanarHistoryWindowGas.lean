-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryDecoratedCollections
public import TiltedIsing.Impl.Sos.PlanarHistoryEnvelopes
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Actual finite planar restricted decorated gas.
Collections have disjoint triangle supports and each
member carries a complete contributing two-stage physical history. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- All compatible connected pattern collections contained in Ω, including ∅. -/
def sosPlanarWindowCollections (Ω : Finset (HexVertex × HexVertex)) :
    Finset (Finset (Finset (HexVertex × HexVertex))) :=
  Ω.powerset.powerset.filter fun F =>
    (∀ P ∈ F, (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) ∧
    (F : Set _).Pairwise fun P Q => Disjoint (triangleSupport P) (triangleSupport Q)

/-- An actual decorated window history, without any realization/window multiplicity. -/
abbrev SosPlanarWindowHistory (φ : PlanarFootprintReference) (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex)) :=
  Σ F : ↥(sosPlanarWindowCollections Ω), ∀ P : ↥F.1, SosPlanarContributingHistory φ β P.1

/-- Product of actual physical Boltzmann weights of the complete components. -/
def sosPlanarWindowWeight (φ : PlanarFootprintReference) (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex)) (h : SosPlanarWindowHistory φ β Ω) : ENNReal :=
  ∏ P : ↥h.1.1, ENNReal.ofReal (Real.exp (-β * (h.2 P).1.excess))

/-- Every component is a connected subpattern of Ω. -/
theorem sosPlanarWindowCollection_member (Ω : Finset (HexVertex × HexVertex))
    (F : ↥(sosPlanarWindowCollections Ω)) (P : ↥F.1) :
    P.1 ⊆ Ω ∧ (honeycomb.induce (triangleSupport P.1 : Set HexVertex)).Connected := by
  have hf := Finset.mem_filter.mp F.2
  exact ⟨Finset.mem_powerset.mp ((Finset.mem_powerset.mp hf.1) P.2), hf.2.1 P.1 P.2⟩

/-- The empty collection is always present. -/
theorem sosPlanarWindowCollections_empty (Ω : Finset (HexVertex × HexVertex)) :
    ∅ ∈ sosPlanarWindowCollections Ω := by
  simp [sosPlanarWindowCollections]

/-- The source restricted gas includes its unique empty history. -/
def sosPlanarWindowEmpty (φ : PlanarFootprintReference) (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex)) : SosPlanarWindowHistory φ β Ω :=
  ⟨⟨∅, sosPlanarWindowCollections_empty Ω⟩, fun P => False.elim (Finset.notMem_empty _ P.2)⟩

/-- Empty-history weight is one, independently of Ω. -/
theorem sosPlanarWindowEmpty_weight (φ : PlanarFootprintReference) (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex)) : sosPlanarWindowWeight φ β Ω (sosPlanarWindowEmpty φ β Ω) = 1 := by
  unfold sosPlanarWindowWeight sosPlanarWindowEmpty
  apply Finset.prod_eq_one
  intro P _
  exact False.elim (Finset.notMem_empty _ P.2)

/-- Summing every internal decoration gives exactly the restricted gas of
literal planar coefficients. The histories themselves remain available. -/
theorem sosPlanarWindowPartition_eq_sum (φ : PlanarFootprintReference) (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex)) :
    (∑' h : SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) =
      ∑ F ∈ sosPlanarWindowCollections Ω, ∏ P ∈ F, sosPlanarEnlargedCoefficientAt φ β P := by
  unfold SosPlanarWindowHistory sosPlanarWindowWeight
  rw [ENNReal.tsum_sigma']
  have hprod (F : ↥(sosPlanarWindowCollections Ω)) :
      (∑' d : ∀ P : ↥F.1, SosPlanarContributingHistory φ β P.1,
        ∏ P : ↥F.1, ENNReal.ofReal (Real.exp (-β * (d P).1.excess))) =
        ∏ P ∈ F.1, sosPlanarEnlargedCoefficientAt φ β P := by
    rw [sosBudget_tsum_pi_prod (fun P : ↥F.1 => SosPlanarContributingHistory φ β P.1)
      (fun P h => ENNReal.ofReal (Real.exp (-β * h.1.excess)))]
    simp_rw [sosPlanarContributingHistory_tsum]
    exact Finset.prod_coe_sort F.1 (sosPlanarEnlargedCoefficientAt φ β)
  simp_rw [hprod]
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (sosPlanarWindowCollections Ω)
    (fun F => ∏ P ∈ F, sosPlanarEnlargedCoefficientAt φ β P)

/-- Positivity and finiteness of the actual restricted planar marked gas.
All normalization assumptions are proved from the empty collection and
literal coefficient envelopes. -/
theorem sosPlanarWindowWeight_normalizable :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)),
      (Ω : Set _) ⊆ φ.tiling →
      (∑' h : SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ 0 ∧
      (∑' h : SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ ⊤ := by
  obtain ⟨C, β₀, hC, henv⟩ := sosPlanarEnlargedParts_envelopes
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  intro n Θ₁ Θ₂ B φ Ω hΩ
  refine ⟨?_, ?_⟩
  · have hh := ENNReal.le_tsum (f := sosPlanarWindowWeight φ β Ω) (sosPlanarWindowEmpty φ β Ω)
    rw [sosPlanarWindowEmpty_weight] at hh
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hh)
  · rw [sosPlanarWindowPartition_eq_sum]
    apply ENNReal.sum_ne_top.mpr
    intro F hF
    apply ENNReal.prod_ne_top
    intro P hP
    have hp := sosPlanarWindowCollection_member Ω ⟨F, hF⟩ ⟨P, hP⟩
    let Q : SosPlanarHistoryPattern := ⟨P, ⟨φ, fun _ hx => hΩ (hp.1 hx)⟩, hp.2⟩
    have hparts := congrArg Prod.fst (sosPlanarEnlargedParts_eq_literal β B.radiusLower Q φ
      (fun _ hx => hΩ (hp.1 hx)))
    change (sosPlanarEnlargedParts β Q).1 = sosPlanarEnlargedCoefficientAt φ β P at hparts
    rw [← hparts]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (henv β hβ n Θ₁ Θ₂ B Q).1

/-- Temperature-only threshold extracted from the proved planar normalization. -/
def sosPlanarKernelThreshold : ℝ :=
  Classical.choose (eventually_atTop.mp sosPlanarWindowWeight_normalizable)

/-- Concrete uniform normalization in the selected source temperature regime. -/
theorem sosPlanarWindowWeight_normalizable_of_threshold {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling) :
    (∑' h : SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ 0 ∧
    (∑' h : SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ ⊤ :=
  Classical.choose_spec (eventually_atTop.mp sosPlanarWindowWeight_normalizable) β hβ n Θ₁ Θ₂ B φ Ω hΩ

/-- The actual planar restricted gas, before recording the local component list. -/
def sosPlanarWindowPMF {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling) :
    PMF (SosPlanarWindowHistory φ β Ω) :=
  PMF.normalize (sosPlanarWindowWeight φ β Ω)
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B φ Ω hΩ).1
    (sosPlanarWindowWeight_normalizable_of_threshold hβ n Θ₁ Θ₂ B φ Ω hΩ).2

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosPlanarWindowCollections`

```lean
def sosPlanarWindowCollections (Ω : Finset (HexVertex × HexVertex)):
 Finset (Finset (Finset (HexVertex × HexVertex)))
```

### `SosPlanarWindowHistory`

```lean
abbrev SosPlanarWindowHistory (φ : PlanarFootprintReference) (β : ℝ)
 (Ω : Finset (HexVertex × HexVertex))
```

### `sosPlanarWindowWeight`

```lean
def sosPlanarWindowWeight (φ : PlanarFootprintReference) (β : ℝ)
 (Ω : Finset (HexVertex × HexVertex)) (h: SosPlanarWindowHistory φ β Ω): ENNReal
```

### `sosPlanarWindowCollection_member`

```lean
theorem sosPlanarWindowCollection_member (Ω : Finset (HexVertex × HexVertex))
 (F: ↥(sosPlanarWindowCollections Ω)) (P: ↥F.1):
 P.1 ⊆ Ω ∧ (honeycomb.induce (triangleSupport P.1 : Set HexVertex)).Connected
```

### `sosPlanarWindowCollections_empty`

```lean
theorem sosPlanarWindowCollections_empty (Ω : Finset (HexVertex × HexVertex)):
 ∅ ∈ sosPlanarWindowCollections Ω
```

### `sosPlanarWindowEmpty`

```lean
def sosPlanarWindowEmpty (φ : PlanarFootprintReference) (β : ℝ)
 (Ω : Finset (HexVertex × HexVertex)): SosPlanarWindowHistory φ β Ω
```

### `sosPlanarWindowEmpty_weight`

```lean
theorem sosPlanarWindowEmpty_weight (φ : PlanarFootprintReference) (β : ℝ)
 (Ω : Finset (HexVertex × HexVertex)): sosPlanarWindowWeight φ β Ω (sosPlanarWindowEmpty φ β Ω) = 1
```

### `sosPlanarWindowPartition_eq_sum`

```lean
theorem sosPlanarWindowPartition_eq_sum (φ : PlanarFootprintReference) (β : ℝ)
 (Ω : Finset (HexVertex × HexVertex)):
 (∑' h: SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) =
 ∑ F ∈ sosPlanarWindowCollections Ω, ∏ P ∈ F, sosPlanarEnlargedCoefficientAt φ β P
```

### `sosPlanarWindowWeight_normalizable`

```lean
theorem sosPlanarWindowWeight_normalizable:
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)),
 (Ω : Set _) ⊆ φ.tiling →
 (∑' h: SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ 0 ∧
 (∑' h: SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ ⊤
```

### `sosPlanarKernelThreshold`

```lean
def sosPlanarKernelThreshold: ℝ
```

### `sosPlanarWindowWeight_normalizable_of_threshold`

```lean
theorem sosPlanarWindowWeight_normalizable_of_threshold {β : ℝ}
 (hβ : sosPlanarKernelThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling):
 (∑' h: SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ 0 ∧
 (∑' h: SosPlanarWindowHistory φ β Ω, sosPlanarWindowWeight φ β Ω h) ≠ ⊤
```

### `sosPlanarWindowPMF`

```lean
def sosPlanarWindowPMF {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PlanarFootprintReference) (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling):
 PMF (SosPlanarWindowHistory φ β Ω)
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
