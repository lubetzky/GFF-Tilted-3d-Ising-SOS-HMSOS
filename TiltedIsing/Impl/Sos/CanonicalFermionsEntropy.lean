-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSelection
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyNode
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

/-! # Canonical SOS fat entropy

§4.2 [`sec:sos-canonical`]. Actual prescribed-sector realizations identify both
canonical branches with the same geometric witness family. Consequently
one may bound their union directly without counting a branch label twice. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance t108CanonicalFermionsEntropyInstance1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Distinct canonical fat patterns of fixed size through a root. No
reference, realization, branch or internal history is a counting label. -/
def sosCanonicalRootedFatPatterns (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :=
  {P : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored P ∧ P.card = s ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected ∧
    (sosCanonicalCoefficients K hK B P).2.2 ≠ 0}

/-- Nonzero canonical fat parts are actual periodic fat parts, with no
extendability premise on the canonical input. -/
theorem sosCanonicalFat_periodic_realization (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
      ∃ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
        (sosCanonicalCoefficients K hK B P).2.2 = sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P := by
  obtain ⟨N, hN⟩ := sosCanonicalCoefficients_parts_eq_selected K hK β
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B P hc hf
  have hh := congrArg Prod.snd (hN n Θ₁ Θ₂ hn hs B P hc)
  by_cases he : Nonempty (SosCanonicalTorusExtension P)
  · exact ⟨(Classical.choice he).reference, (Classical.choice he).monotone, by
      simpa only [sosCanonicalSelectedCoefficientReference, dif_pos he, sosSelectedPeriodicParts] using hh⟩
  · exact False.elim (hf (by simpa only [sosCanonicalSelectedCoefficientReference, dif_neg he,
      sosSelectedPeriodicParts] using hh))

/-- Conditional numerical, fatness and rooted entropy clauses of
`thm:history-rg-input#entropy-combination`, §4.2 [`sec:sos-canonical`].
Only `SosMixedEnvelopesStatement` is added to the source hypotheses. -/
theorem sosCanonicalFermions_entropyCombination_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∃ (C : ℝ) (η e : ℝ → ℝ), 0 < C ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2) (N : ℕ),
      ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
      (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
        (sosCanonicalCoefficients K hK B P).1 =
          (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2 ∧
        (sosCanonicalCoefficients K hK B P).1 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) ∧
        (sosCanonicalCoefficients K hK B P).2.1 ≤ ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.card)) ∧
        (sosCanonicalCoefficients K hK B P).2.2 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card))) ∧
      (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
        2 * Real.sqrt β < (P.card : ℝ) ∧
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) ⟨η β, hη⟩ ⟨historyRadius β/2, hr⟩) ∧
      (∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        Finite (sosCanonicalRootedFatPatterns K hK B root s) ∧
        (Nat.card (sosCanonicalRootedFatPatterns K hK B root s) : ℝ) ≤
          Real.exp ((e β + 1/(n : ℝ)) * (s : ℝ))) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosCanonicalCoefficients_envelopes
  obtain ⟨η, e, hηlim, helim, hfam⟩ := sosMarkedInput_familyProperties_node
  obtain ⟨c, C', D, C₀, η', hc, hC', hD, hC₀, hη', hcount, hm⟩ := hMixed.2
  refine ⟨C, η, e, hC, hηlim, helim, ?_⟩
  intro K hK
  filter_upwards [hfam, hm, eventually_ge_atTop β₀] with β hfam hm hβ
  obtain ⟨hη, hr, N₁, hN₁⟩ := hfam
  obtain ⟨hη', hr', hmix, _⟩ := hm
  obtain ⟨N₂, hN₂⟩ := sosCanonicalFat_periodic_realization K hK β
  refine ⟨hη, hr, max N₁ N₂, ?_⟩
  intro n Θ₁ Θ₂ hn hs B
  have hn₁ := (le_max_left N₁ N₂).trans hn
  have hn₂ := (le_max_right N₁ N₂).trans hn
  have hmem (P : Finset (PeriodicTile n Θ₁ Θ₂))
      (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) (hf : (sosCanonicalCoefficients K hK B P).2.2 ≠ 0) :
      periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂ := by
    obtain ⟨φ, hφ, he⟩ := hN₂ n Θ₁ Θ₂ hn₂ hs B P hc hf
    exact (hN₁ n Θ₁ Θ₂ hn₁).1 φ hφ B P (fun hz => hf (he.trans hz))
  refine ⟨?_, ?_, ?_⟩
  · intro P
    exact ⟨sosCanonicalCoefficients_eq_thin_add_fat K hK B P, hb β hβ K hK n Θ₁ Θ₂ B P⟩
  · intro P hc hf
    obtain ⟨φ, hφ, he⟩ := hN₂ n Θ₁ Θ₂ hn₂ hs B P hc hf
    exact ⟨((hmix n Θ₁ Θ₂ φ hφ B).2 P).2.2.2.2 (fun hz => hf (he.trans hz)) |>.1,
      (hN₁ n Θ₁ Θ₂ hn₁).2.1 _ (hmem P hc hf)⟩
  · intro root s
    have hmem' (U : sosCanonicalRootedFatPatterns K hK B root s) := hmem U.val U.property.2.2.2.1 U.property.2.2.2.2
    let f : sosCanonicalRootedFatPatterns K hK B root s →
        rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root := fun U =>
      ⟨periodicTilePattern n Θ₁ Θ₂ U.val, hmem' U,
        (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
        by simpa only [periodicTilePattern_support] using U.property.2.2.1⟩
    have hi : Function.Injective f := by
      intro U V he
      exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1 (congrArg Subtype.val he))
    haveI : Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂ s root) := by
      unfold rootedMarkedWitnesses
      infer_instance
    letI := Finite.of_injective f hi
    refine ⟨inferInstance, ?_⟩
    by_cases hsize : historyBudget β ≤ (s : ℝ)
    · apply ((Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi)).trans
        ((hN₁ n Θ₁ Θ₂ hn₁).2.2 root s hsize).2).trans
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)
    · haveI : IsEmpty (sosCanonicalRootedFatPatterns K hK B root s) := by
        refine ⟨fun U => hsize ?_⟩
        have hh := (hmem' U).1
        rwa [periodicTilePattern_card_black U.property.1, U.property.2.1] at hh
      simpa using Real.exp_nonneg ((e β + 1/(n : ℝ)) * (s : ℝ))

end
end TiltedIsing.Impl.Sos
end

/-!
## `thm:history-rg-input#entropy-combination`

Source: §4.2 [`sec:sos-canonical`]. All statements are verbatim in the module namespace and section context.

```lean
def sosCanonicalRootedFatPatterns (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
```

```lean
theorem sosCanonicalFat_periodic_realization (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K) (β : ℝ):
 ∃ N: ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
 ∃ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
 (sosCanonicalCoefficients K hK B P).2.2 = sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P
```

```lean
theorem sosCanonicalFermions_entropyCombination_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement):
 ∃ (C: ℝ) (η e: ℝ → ℝ), 0 < C ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β / 2) (N: ℕ),
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (sosCanonicalCoefficients K hK B P).1 =
 (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2 ∧
 (sosCanonicalCoefficients K hK B P).1 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.1 ≤ ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.2 ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card))) ∧
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
 2 * Real.sqrt β < (P.card: ℝ) ∧
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _) ⟨η β, hη⟩ ⟨historyRadius β/2, hr⟩) ∧
 (∀ (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ+),
 Finite (sosCanonicalRootedFatPatterns K hK B root s) ∧
 (Nat.card (sosCanonicalRootedFatPatterns K hK B root s): ℝ) ≤
 Real.exp ((e β + 1/(n: ℝ)) * (s: ℝ)))
```

* Conditional premise: `hMixed: SosMixedEnvelopesStatement` is exactly the sole additional hypothesis.
* Absolute C and the two vanishing rates η,e precede slope ranges, temperatures, periods, scales, patterns and roots. The displayed 1/n correction has absolute constant 1.
* thresholds occur as `∀ᶠ β, ∃ N, ∀ n ≥ N`; every source scale object is universal.
* The first conjunct gives the exact split and all three numerical envelopes on every canonical pattern.
* The second conjunct gives the strict minimum fat size `2 * sqrt β < |P|` and the source `(ηβ,Rβ/2)` fatness, including wrapping patterns.
* The last conjunct counts distinct black-anchored patterns of size s through a root; realizations, reference choices, internal histories and branch labels are absent.
* The common actual six-class family bounds the union of the planar and periodic branches directly. This stronger estimate avoids a factor-two overcount and implies the source entropy bound.
-/
