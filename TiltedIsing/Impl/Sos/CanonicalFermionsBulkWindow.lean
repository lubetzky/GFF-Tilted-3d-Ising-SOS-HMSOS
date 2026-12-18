-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryDecoratedCollections
public import TiltedIsing.Impl.Sos.PlanarHistoryEnvelopes
public import TiltedIsing.Impl.Dimers.HmsosFermions

/-! # Literal window-restricted planar SOS decorations
§4.2 [`sec:sos-canonical`]. Each term retains complete connected
physical two-step histories; patterns outside the physical window have
an empty decoration carrier. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact admissibility of a connected physical interaction pattern in Ω. -/
def SosBulkWindowPatternValid {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m))) : Prop :=
  IsPhysicalWindowPattern G P ∧
  let Q := hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P)
  Q ⊆ Ω ∧ (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected ∧
    ∃ φ : PlanarFootprintReference, (Q : Set _) ⊆ φ.tiling

/-- Complete connected planar histories of the physical pattern. An
invalid auxiliary/window pattern has no histories and contributes zero. -/
def SosBulkWindowDecoration {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m))) : Type :=
  if h : SosBulkWindowPatternValid G b u Ω P then
    SosPlanarContributingHistory (Classical.choose h.2.2.2) β
      (hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P))
  else Empty

/-- The actual physical Boltzmann weight of a window decoration. -/
def sosBulkWindowDecorationWeight {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m))) : SosBulkWindowDecoration G b u β Ω P → ENNReal := by
  intro h
  by_cases hp : SosBulkWindowPatternValid G b u Ω P
  · rw [SosBulkWindowDecoration, dif_pos hp] at h
    exact ENNReal.ofReal (Real.exp (-β * h.1.excess))
  · rw [SosBulkWindowDecoration, dif_neg hp] at h
    exact h.elim

/-- Literal enlarged planar coefficient, with every physical internal
history summed and with the source Ω restriction on enlarged patterns. -/
def sosBulkWindowActivity {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m))) : ENNReal :=
  ∑' h : SosBulkWindowDecoration G b u β Ω P, sosBulkWindowDecorationWeight G b u β Ω P h

/-- Complex coefficient used by the exact finite Grassmann algebra. -/
def sosBulkWindowCoefficient {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m))) : ℂ :=
  ((sosBulkWindowActivity G b u β Ω P).toReal : ℂ)

/-- No auxiliary edge receives an interaction coefficient. -/
theorem sosBulkWindowCoefficient_supported {m : ℕ} (G : FiniteBipartiteGraph m)
    (b u : Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) :
    WindowSupportedCoefficients G (sosBulkWindowCoefficient G b u β Ω) := by
  intro P hp
  have hn : ¬ SosBulkWindowPatternValid G b u Ω P := fun h => hp h.1
  haveI : IsEmpty (SosBulkWindowDecoration G b u β Ω P) := by
    rw [SosBulkWindowDecoration, dif_neg hn]
    infer_instance
  simp [sosBulkWindowCoefficient, sosBulkWindowActivity]

/-- Complete finite compatible window collections, retaining every outer
and inner defect in each component history. -/
abbrev SosBulkWindowHistory {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R : Finset (WindowEdge G)) :=
  Σ C : {C : Finset (BipartitePattern (completeWindowGraph (m+m))) // WindowAllowedFamily G R C},
    ∀ P : ↥C.1, SosBulkWindowDecoration G b u β Ω P.1

/-- Product of the actual independent component weights. -/
def sosBulkWindowHistoryWeight {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R : Finset (WindowEdge G))
    (h : SosBulkWindowHistory G b u β Ω R) : ENNReal :=
  ∏ P : ↥h.1.1, sosBulkWindowDecorationWeight G b u β Ω P.1 (h.2 P)

/-- The literal partition function over complete finite decorated histories. -/
def sosBulkWindowHistoryPartition {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R : Finset (WindowEdge G)) : ENNReal :=
  ∑' h : SosBulkWindowHistory G b u β Ω R, sosBulkWindowHistoryWeight G b u β Ω R h

/-- Summing all internal histories gives the compatible collection gas,
including its empty collection, without replacing any physical weight. -/
theorem sosBulkWindowHistoryPartition_eq_sum {m : ℕ} (G : FiniteBipartiteGraph m)
    (b u : Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (R : Finset (WindowEdge G)) :
    sosBulkWindowHistoryPartition G b u β Ω R =
      ∑ C : Finset (BipartitePattern (completeWindowGraph (m+m))),
        if WindowAllowedFamily G R C then ∏ P ∈ C, sosBulkWindowActivity G b u β Ω P else 0 := by
  unfold sosBulkWindowHistoryPartition sosBulkWindowHistoryWeight SosBulkWindowHistory
  rw [ENNReal.tsum_sigma']
  have he : ∀ C : {C : Finset (BipartitePattern (completeWindowGraph (m+m))) // WindowAllowedFamily G R C},
      (∑' d : ∀ P : ↥C.1, SosBulkWindowDecoration G b u β Ω P.1,
        ∏ P : ↥C.1, sosBulkWindowDecorationWeight G b u β Ω P.1 (d P)) =
      ∏ P ∈ C.1, sosBulkWindowActivity G b u β Ω P := by
    intro C
    rw [sosBudget_tsum_pi_prod]
    exact Finset.prod_coe_sort C.1 (sosBulkWindowActivity G b u β Ω)
  simp_rw [he]
  rw [tsum_fintype]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (WindowAllowedFamily G R)) (by simp)
    (fun C => ∏ P ∈ C, sosBulkWindowActivity G b u β Ω P)).symm

/-- On every valid source pattern the activity is literally its bulk
history coefficient. The chosen containing reference is auxiliary. -/
theorem sosBulkWindowActivity_eq_parts {m : ℕ} (G : FiniteBipartiteGraph m)
    (b u : Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (m+m)))
    (hp : SosBulkWindowPatternValid G b u Ω P) :
    sosBulkWindowActivity G b u β Ω P =
      (sosPlanarEnlargedParts β
        ⟨hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P), hp.2.2.2, hp.2.2.1⟩).1 := by
  let e : SosBulkWindowDecoration G b u β Ω P ≃
      SosPlanarContributingHistory (Classical.choose hp.2.2.2) β
        (hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P)) :=
    Equiv.cast (dif_pos hp)
  change (∑' h, sosBulkWindowDecorationWeight G b u β Ω P h) = _
  change _ = sosPlanarEnlargedCoefficientAt (Classical.choose hp.2.2.2) β
    (hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P))
  rw [← sosPlanarContributingHistory_tsum]
  rw [← e.tsum_eq (fun h => ENNReal.ofReal (Real.exp (-β * h.1.excess)))]
  apply tsum_congr
  intro h
  simp [sosBulkWindowDecorationWeight, hp, e, Equiv.cast_apply]
  rfl

/-- The window history sums are finite in the source temperature regime;
conversion to real coefficients therefore retains every physical weight. -/
theorem sosBulkWindowActivity_eventually_finite :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
      (Ω : Finset (HexVertex × HexVertex)) (P : BipartitePattern (completeWindowGraph (m+m))),
      sosBulkWindowActivity G b u β Ω P ≠ ⊤ := by
  obtain ⟨C, β₀, hC, henv⟩ := sosPlanarEnlargedParts_envelopes
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  intro n Θ₁ Θ₂ B m G b u Ω P
  by_cases hp : SosBulkWindowPatternValid G b u Ω P
  · rw [sosBulkWindowActivity_eq_parts G b u β Ω P hp]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (henv β hβ n Θ₁ Θ₂ B ⟨_, hp.2.2.2, hp.2.2.1⟩).1
  · haveI : IsEmpty (SosBulkWindowDecoration G b u β Ω P) := by
      rw [SosBulkWindowDecoration, dif_neg hp]
      infer_instance
    simp [sosBulkWindowActivity]

/-- A faithful real-valued window partition equals the exact pattern
polynomial after every internal physical history has been summed. -/
theorem sosBulkWindowHistoryPartition_toReal :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
      (Ω : Finset (HexVertex × HexVertex)) (R : Finset (WindowEdge G)),
      sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤ ∧
      ((sosBulkWindowHistoryPartition G b u β Ω R).toReal : ℂ) =
        windowRecordPatternPolynomial G (sosBulkWindowCoefficient G b u β Ω) R := by
  filter_upwards [sosBulkWindowActivity_eventually_finite] with β hf
  intro n Θ₁ Θ₂ B m G b u Ω R
  have hterm (C : Finset (BipartitePattern (completeWindowGraph (m+m)))) :
      (if WindowAllowedFamily G R C then ∏ P ∈ C, sosBulkWindowActivity G b u β Ω P else 0) ≠ ⊤ := by
    split_ifs
    · exact ENNReal.prod_ne_top (fun P hP => hf n Θ₁ Θ₂ B m G b u Ω P)
    · exact ENNReal.zero_ne_top
  rw [sosBulkWindowHistoryPartition_eq_sum]
  refine ⟨ENNReal.sum_ne_top.mpr (fun C hC => hterm C), ?_⟩
  rw [ENNReal.toReal_sum (fun C hC => hterm C), Complex.ofReal_sum]
  unfold windowRecordPatternPolynomial
  apply Finset.sum_congr rfl
  intro C _
  split_ifs
  · simp only [ENNReal.toReal_prod, Complex.ofReal_prod, sosBulkWindowCoefficient]
  · simp

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `SosBulkWindowPatternValid`

```lean
def SosBulkWindowPatternValid {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m))): Prop
```

### `SosBulkWindowDecoration`

```lean
def SosBulkWindowDecoration {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m))): Type
```

### `sosBulkWindowDecorationWeight`

```lean
def sosBulkWindowDecorationWeight {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m))): SosBulkWindowDecoration G b u β Ω P → ENNReal
```

### `sosBulkWindowActivity`

```lean
def sosBulkWindowActivity {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m))): ENNReal
```

### `sosBulkWindowCoefficient`

```lean
def sosBulkWindowCoefficient {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m))): ℂ
```

### `sosBulkWindowCoefficient_supported`

```lean
theorem sosBulkWindowCoefficient_supported {m: ℕ} (G: FiniteBipartiteGraph m)
 (b u: Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex)):
 WindowSupportedCoefficients G (sosBulkWindowCoefficient G b u β Ω)
```

### `SosBulkWindowHistory`

```lean
abbrev SosBulkWindowHistory {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R: Finset (WindowEdge G))
```

### `sosBulkWindowHistoryWeight`

```lean
def sosBulkWindowHistoryWeight {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R: Finset (WindowEdge G))
 (h: SosBulkWindowHistory G b u β Ω R): ENNReal
```

### `sosBulkWindowHistoryPartition`

```lean
def sosBulkWindowHistoryPartition {m: ℕ} (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (R: Finset (WindowEdge G)): ENNReal
```

### `sosBulkWindowHistoryPartition_eq_sum`

```lean
theorem sosBulkWindowHistoryPartition_eq_sum {m: ℕ} (G: FiniteBipartiteGraph m)
 (b u: Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (R: Finset (WindowEdge G)):
 sosBulkWindowHistoryPartition G b u β Ω R =
 ∑ C: Finset (BipartitePattern (completeWindowGraph (m+m))),
 if WindowAllowedFamily G R C then ∏ P ∈ C, sosBulkWindowActivity G b u β Ω P else 0
```

### `sosBulkWindowActivity_eq_parts`

```lean
theorem sosBulkWindowActivity_eq_parts {m: ℕ} (G: FiniteBipartiteGraph m)
 (b u: Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (P: BipartitePattern (completeWindowGraph (m+m)))
 (hp: SosBulkWindowPatternValid G b u Ω P):
 sosBulkWindowActivity G b u β Ω P =
 (sosPlanarEnlargedParts β
 ⟨hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P), hp.2.2.2, hp.2.2.1⟩).1
```

### `sosBulkWindowActivity_eventually_finite`

```lean
theorem sosBulkWindowActivity_eventually_finite:
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (m: ℕ) (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (Ω : Finset (HexVertex × HexVertex)) (P: BipartitePattern (completeWindowGraph (m+m))),
 sosBulkWindowActivity G b u β Ω P ≠ ⊤
```

### `sosBulkWindowHistoryPartition_toReal`

```lean
theorem sosBulkWindowHistoryPartition_toReal:
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (m: ℕ) (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (Ω : Finset (HexVertex × HexVertex)) (R: Finset (WindowEdge G)),
 sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤ ∧
 ((sosBulkWindowHistoryPartition G b u β Ω R).toReal: ℂ) =
 windowRecordPatternPolynomial G (sosBulkWindowCoefficient G b u β Ω) R
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
