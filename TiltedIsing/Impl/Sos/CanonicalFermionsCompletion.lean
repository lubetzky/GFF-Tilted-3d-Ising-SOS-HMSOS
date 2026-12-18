-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalEnvelopes
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode
public import TiltedIsing.Impl.RG.CanonicalPhysicalPatternGas

/-! # Canonical SOS matching completion

The literal completion of §4.2 [`sec:sos-canonical`] and its physical identity at
§4.2 [`sec:sos-canonical`]. The sum is defined on every torus matching. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance t108CanonicalFermionsCompletionInstance1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The canonical SOS completion on any matching, including other sectors
(§4.2 [`sec:sos-canonical`]). Collections have disjoint triangle supports. -/
def sosCanonicalCompletion (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ENNReal :=
  ∑ F ∈ canonicalCompletionCollections M, ∏ P ∈ F, (sosCanonicalCoefficients K hK B P).1

/-- The empty collection contributes one on every sector. -/
theorem sosCanonicalCompletion_one_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    1 ≤ sosCanonicalCompletion K hK B M := by
  have he : (∅ : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) ∈ canonicalCompletionCollections M := by
    simp [canonicalCompletionCollections]
  have hh := Finset.single_le_sum (fun F (_ : F ∈ canonicalCompletionCollections M) =>
    show (0 : ENNReal) ≤ ∏ P ∈ F, (sosCanonicalCoefficients K hK B P).1 from bot_le) he
  simpa [sosCanonicalCompletion] using hh

/-- A nonzero enlarged coefficient forces a connected pattern in the actual matching. -/
theorem sosEnlargedCoefficients_nonzero_pattern {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hne : sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P ≠ 0) :
    P ⊆ canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
  have hex : ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosEnlargedSummandIncluded B h P := by
    by_contra hn
    apply hne
    unfold sosEnlargedCoefficients
    apply ENNReal.tsum_eq_zero.mpr
    intro h
    exact if_neg (fun hi => hn ⟨h, hi⟩)
  obtain ⟨h, hi⟩ := hex
  refine ⟨?_, sosEnlargedSummand_pattern_connected B h P hi⟩
  intro p hp
  apply referenceTiles_subset_canonicalMatching
  have hpu : p ∈ sosEnlargedHistoryUnion B h := hi.2.symm ▸ hp
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hpu
  exact sosEnlargedComponentPattern_subset_reference B h C hC

/-- Regrouping the actual history sum into finite matching collections keeps every
internal history weight (§4.2 [`sec:sos-canonical`]). -/
theorem sosHistoryPartition_eq_matchingPatternSum {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) =
      ∑ F ∈ canonicalCompletionCollections (physicalFootprintReference φ hφ).matching.descend,
        ∏ P ∈ F, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P := by
  rw [(sosMixedEnvelopes_enlargedExpansion_node B).2.2]
  let M := (physicalFootprintReference φ hφ).matching.descend
  let S : Set (EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂)) :=
    {G | ∀ P ∈ G.val, P ⊆ canonicalMatchingTiles M ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected}
  have hr : (∑' G : S, ∏ P ∈ G.val.val, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P) =
      ∑' G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
        ∏ P ∈ G.val, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P := by
    apply tsum_subtype_eq_of_support_subset
      (s := S) (f := fun G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂) =>
        ∏ P ∈ G.val, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P)
    intro G hG P hP
    apply sosEnlargedCoefficients_nonzero_pattern B φ hφ P
    intro hz
    exact hG (Finset.prod_eq_zero hP hz)
  rw [← hr]
  let e := CanonicalPeriodicGas.physicalCollectionEquiv M
  trans ∑' F : ↥(canonicalCompletionCollections M),
    ∏ P ∈ F.val, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P
  · exact e.tsum_eq (fun F => ∏ P ∈ F.val, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P)
  · rw [tsum_fintype]
    exact Finset.sum_coe_sort (canonicalCompletionCollections M)
      (fun F => ∏ P ∈ F, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P)

/-- Conditional completion identity and off-sector finiteness/positivity,
`thm:history-rg-input#completion-identity`, §4.2 [`sec:sos-canonical`].
The sole additional hypothesis is the exact mixed-envelope statement. -/
theorem sosCanonicalFermions_completionIdentity_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement) :
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
      (∀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
        sosCanonicalCompletion K hK B M ≠ ⊤ ∧ 0 < sosCanonicalCompletion K hK B M) ∧
      (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
        sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
          ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosCanonicalCoefficients_envelopes
  intro K hK
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  obtain ⟨N, hN⟩ := sosCanonicalCoefficients_eq_periodic K hK β
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B
  refine ⟨?_, ?_⟩
  · intro M
    refine ⟨?_, lt_of_lt_of_le (by norm_num) (sosCanonicalCompletion_one_le K hK B M)⟩
    apply ne_of_lt
    unfold sosCanonicalCompletion
    apply ENNReal.sum_lt_top.mpr
    intro F hF
    apply ENNReal.prod_lt_top
    intro P hP
    exact (hb β hβ K hK n Θ₁ Θ₂ B P).1.trans_lt ENNReal.ofReal_lt_top
  · intro φ hφ
    rw [sosHistoryPartition_eq_matchingPatternSum B φ hφ]
    apply Finset.sum_congr rfl
    intro F hF
    apply Finset.prod_congr rfl
    intro P hP
    have hp := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hP
    have hpat : P ⊆ canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend ∧
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
      simpa only [canonicalCompletionPatterns, Finset.mem_filter, Finset.mem_powerset] using hp
    exact congrArg Prod.fst (hN n Θ₁ Θ₂ hn hs B φ hφ P
      (fun _ hx => canonicalMatchingTiles_subset_reference (physicalFootprintReference φ hφ) (hpat.1 hx)) hpat.2)

end
end TiltedIsing.Impl.Sos
end

/-!
## `thm:history-rg-input#completion-identity`

Source: §4.2 [`sec:sos-canonical`]. All statements are verbatim in the module namespace and section context.

```lean
def sosCanonicalCompletion (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)): ENNReal
```

```lean
theorem sosCanonicalCompletion_one_le (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)):
 1 ≤ sosCanonicalCompletion K hK B M
```

```lean
theorem sosEnlargedCoefficients_nonzero_pattern {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hne: sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P ≠ 0):
 P ⊆ canonicalMatchingTiles (physicalFootprintReference φ hφ).matching.descend ∧
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected
```

```lean
theorem sosHistoryPartition_eq_matchingPatternSum {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1):
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) =
 ∑ F ∈ canonicalCompletionCollections (physicalFootprintReference φ hφ).matching.descend,
 ∏ P ∈ F, sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P
```

```lean
theorem sosCanonicalFermions_completionIdentity_of_mixedEnvelopes
 (_hMixed: SosMixedEnvelopesStatement):
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
 (∀ M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
 sosCanonicalCompletion K hK B M ≠ ⊤ ∧ 0 < sosCanonicalCompletion K hK B M) ∧
 (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
 sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
 ∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess)))
```

* Conditional premise: `_hMixed: SosMixedEnvelopesStatement` is exactly the sole additional hypothesis; this is a helper, not an unconditional source node.
* Standing compact slope range is `K,hK`; large temperature and period thresholds have the order `∀ᶠ β, ∃ n₀, ∀ n ≥ n₀`.
* Every scale object and matching is universal; off-sector finiteness and positivity are the first conjunct.
* The prescribed physical matching is `(physicalFootprintReference φ hφ).matching.descend`; the second conjunct equates its completion to the literal complete two-step history partition.
* The definition sums products over `canonicalCompletionCollections`, which imposes connected containment and disjoint triangle supports. The empty collection supplies positivity; coefficient finiteness is proved.
-/
