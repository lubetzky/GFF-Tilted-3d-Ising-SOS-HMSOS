-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFiniteFamilyRealization
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyNode
public import TiltedIsing.Impl.RG.PeriodicMarkedWitnesses

/-! # Planar SOS fat entropy through common family realizations
§4.2 [`sec:sos-canonical`]. Every finite family is injected into one common
large torus before applying the rooted count. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
local instance rootedFamilyTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Intrinsic planar fat support family; only the pattern is counted. -/
def sosPlanarRootedFatFamily (β : ℝ) (root : HexVertex) (s : ℕ) : Set SosPlanarHistoryPattern :=
  {P | P.tiles.card = s ∧ root ∈ triangleSupport P.tiles ∧ (sosPlanarEnlargedParts β P).2.2 ≠ 0}

/-- Finite planar families obey the same rooted fat entropy bound as their
simultaneous periodic images. No containing-reference labels are counted. -/
theorem sosPlanarRootedFatFamily_finite_count :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (root : HexVertex) (s : ℕ+) (F : Finset SosPlanarHistoryPattern),
        (F : Set _) ⊆ sosPlanarRootedFatFamily β root s →
          (F.card : ℝ) ≤ Real.exp (e β * (s : ℝ)) := by
  obtain ⟨η, e, hη, he, hfamily⟩ := sosMarkedInput_familyProperties_node
  refine ⟨e, he, ?_⟩
  filter_upwards [hfamily] with β hfam
  obtain ⟨hη, hr, N₁, hfam⟩ := hfam
  intro n Θ₁ Θ₂ B root s F hF
  obtain ⟨N₂, hN₂⟩ := sosPlanarHistoryFiniteFamily_realization B F
  let N : ℕ+ := ⟨max N₁ N₂ + 1, by omega⟩
  have hn₁ : N₁ ≤ (N : ℕ) := by dsimp [N]; omega
  have hn₂ : N₂ ≤ (N : ℕ) := by dsimp [N]; omega
  obtain ⟨hinj, hreal⟩ := hN₂ N hn₂
  have hblack (P : SosPlanarHistoryPattern) :
      PeriodicBlackAnchored (P.tiles.image (projectPeriodicTile N N N)) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact projectPeriodicTile_black N N N a (sosPlanarHistoryPattern_tile_data P a ha).2
  have hsize (P : SosPlanarHistoryPattern) (hP : P ∈ F) :
      (periodicTilePattern N N N (P.tiles.image (projectPeriodicTile N N N))).card = s := by
    obtain ⟨ψ, hψ, S, hc, heq⟩ := hreal P hP
    rw [periodicTilePattern_card_black (hblack P), hc]
    exact (hF hP).1

  have hmem (P : SosPlanarHistoryPattern) (hP : P ∈ F) :
      periodicTilePattern N N N (P.tiles.image (projectPeriodicTile N N N)) ∈ sosMarkedWitnessFamily β N N N := by
    obtain ⟨ψ, hψ, S, hc, heq⟩ := hreal P hP
    apply (hfam N N N hn₁).1 ψ hψ S _
    intro hz
    apply (hF hP).2.2
    have hh := congrArg (fun p : ENNReal × ENNReal × ENNReal => p.2.2) heq
    exact hh.symm.trans hz
  let f : ↥F → rootedMarkedWitnesses sosMarkedWitnessConstant β N N N s
      (quotientHex (diagonalLattice N N N) root) := fun P =>
    ⟨periodicTilePattern N N N (P.1.tiles.image (projectPeriodicTile N N N)), hmem P.1 P.2,
      hsize P.1 P.2, by
        have hh := periodicPatternSupport_project N N N P.1.tiles
          (fun a ha => (sosPlanarHistoryPattern_tile_data P.1 a ha).2)
        have hroot' : quotientHex (diagonalLattice N N N) root ∈
            periodicPatternSupport N N N (P.1.tiles.image (projectPeriodicTile N N N)) := by
          rw [hh]
          simp only [Finset.mem_image]
          exact ⟨root, (hF P.2).2.1, rfl⟩
        simpa only [periodicTilePattern_support] using hroot' ⟩
  have hi : Function.Injective f := by
    intro P Q heq
    apply Subtype.ext
    apply hinj P.2 Q.2
    exact periodicTilePattern_injective_black (hblack P.1) (hblack Q.1) (congrArg Subtype.val heq)
  by_cases hne : F.Nonempty
  · obtain ⟨P, hP⟩ := hne
    have hbudget : historyBudget β ≤ (s : ℝ) := by
      have hh := (hmem P hP).1
      rwa [hsize P hP] at hh
    have hc := (hfam N N N hn₁).2.2 (quotientHex (diagonalLattice N N N) root) s hbudget
    letI := hc.1
    have hn := Nat.card_le_card_of_injective f hi
    have hcardF : Nat.card ↥F = F.card := by simp
    rw [hcardF] at hn
    exact (Nat.cast_le.mpr hn).trans hc.2

  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- The complete intrinsic planar fat family is finite and has vanishing
rooted entropy, with no torus correction and no reference counting labels. -/
theorem sosPlanarRootedFatFamily_count :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (root : HexVertex) (s : ℕ+),
        (sosPlanarRootedFatFamily β root s).Finite ∧
        ((sosPlanarRootedFatFamily β root s).ncard : ℝ) ≤ Real.exp (e β * (s : ℝ)) := by
  obtain ⟨e, he, hbound⟩ := sosPlanarRootedFatFamily_finite_count
  refine ⟨e, he, ?_⟩
  filter_upwards [hbound] with β hb
  intro n Θ₁ Θ₂ B root s
  have hfin : (sosPlanarRootedFatFamily β root s).Finite := by
    by_contra hinf
    obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈Real.exp (e β * (s : ℝ))⌉₊+1)
    have hh := hb n Θ₁ Θ₂ B root s F hF
    rw [hc, Nat.cast_add, Nat.cast_one] at hh
    have hceil := Nat.le_ceil (Real.exp (e β * (s : ℝ)))
    linarith
  refine ⟨hfin, ?_⟩
  simpa only [Set.ncard_eq_toFinset_card _ hfin] using hb n Θ₁ Θ₂ B root s hfin.toFinset (fun P hP => hfin.mem_toFinset.mp hP)

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosPlanarRootedFatFamily`

```lean
def sosPlanarRootedFatFamily (β : ℝ) (root: HexVertex) (s: ℕ): Set SosPlanarHistoryPattern
```

### `sosPlanarRootedFatFamily_finite_count`

```lean
theorem sosPlanarRootedFatFamily_finite_count:
 ∃ e: ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: HexVertex) (s: ℕ+) (F: Finset SosPlanarHistoryPattern),
 (F: Set _) ⊆ sosPlanarRootedFatFamily β root s →
 (F.card: ℝ) ≤ Real.exp (e β * (s: ℝ))
```

### `sosPlanarRootedFatFamily_count`

```lean
theorem sosPlanarRootedFatFamily_count:
 ∃ e: ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: HexVertex) (s: ℕ+),
 (sosPlanarRootedFatFamily β root s).Finite ∧
 ((sosPlanarRootedFatFamily β root s).ncard: ℝ) ≤ Real.exp (e β * (s: ℝ))
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
