-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.MixedSummandSplit
import TiltedIsing.Impl.RG.MarkedCollectionNumerics
import TiltedIsing.Impl.RG.MarkedActivityNumerics
public import TiltedIsing.Impl.RG.ArbitraryMarkedEnvelope
public import TiltedIsing.Impl.Lozenge.TorusSetting

import Mathlib.Tactic

/-!
# Marked condition in the HMSOS RG input

The marked-family clause in §6.2.3 [`sec:hmsos-rooting`]. The enlarged witness
constant is the one supplied jointly for both containments by `markedWitnessFamily_complete`;
the physical six-class envelope uses that same constant. A lower bound on the flat-torus
systole converts its volume condition into the source's sufficiently-large-period quantifier.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

private theorem checkMarked_flatTorusSystole_lower_bound (n Θ₁ Θ₂ : ℕ+) :
    (n : ℝ) / 3 ≤ flatTorusSystole n Θ₁ Θ₂ := by
  apply le_csInf
  · refine ⟨periodDistance true (realHex (diagonalPeriods n Θ₁ Θ₂ (1, 0))) 0, ?_⟩
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (1, 0), ⟨(1, 0), rfl⟩, ?_, rfl⟩
    have hn := n.pos
    have hΘ := Θ₁.pos
    intro hz
    have hx := congrArg Prod.fst hz
    simp [diagonalPeriods_apply] at hx
    omega
  · rintro r ⟨d, hd, hne, rfl⟩
    have hl := diagonalLattice_shortest n Θ₁ Θ₂ d hd hne
    have hlR : (n : ℝ) ≤ coordinateLength (realHex d) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast hl
    have hm := (periodDistance_comparison true (realHex d) 0).1
    simp only [sub_zero] at hm
    have hscaled : (n : ℝ) / 3 ≤ periodDistance true (realHex d) 0 := by
      exact (div_le_div_of_nonneg_right hlR
        (by norm_num : 0 ≤ (3 : ℝ))).trans hm
    exact hscaled

private theorem hmsosRgInput_markedWitnessFamily_complete :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ Sos.historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
      Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      (∀ (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        periodicMixedFatCoefficient φ z (Sos.historyBudget β) (Sos.historyLength β)
          (Sos.historyRadius β) (Sos.historyThinThreshold β) hR P ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily C β n Θ₁ Θ₂) ∧
      (∀ D : Finset (TransverseTorus n Θ₁ Θ₂), PeriodicSupportConnected D →
        periodicFootprintBad φ (Sos.historyBudget β) D →
        periodicTilePattern n Θ₁ Θ₂
          (periodicFootprintWitness φ D (Sos.historyLength β) (Sos.historyRadius β) hR) ∈
            markedWitnessFamily C β n Θ₁ Θ₂) := by
  classical
  obtain ⟨Cf, cf, hCf, hcf, hfat⟩ := periodicMixedFatCoefficient_mem_markedWitnessFamily
  obtain ⟨Cg, cg, hCg, hcg, _, _, hgeom, _⟩ := periodicWitness 75 (by norm_num)
  let C := max Cf Cg
  let c := min cf cg
  refine ⟨C, c, hCf.trans (le_max_left _ _), lt_min hcf hcg, ?_⟩
  filter_upwards [hfat, witnessScales_eventually hCg hcg (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (0 : ℝ)] with β hfat hsc hβ
  obtain ⟨hR, hfat⟩ := hfat
  have hB : Sos.historyBudget β = witnessBudget β := by
    unfold Sos.historyBudget witnessBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have hL : Cg * Sos.historyRadius β ^ 2 ≤ Sos.historyLength β := hsc.2.2.1
  have hBL : Cg * Sos.historyLength β ≤ Sos.historyBudget β := by rw [hB]; exact hsc.2.2.2.1
  refine ⟨hR, ?_⟩
  intro n Θ₁ Θ₂ φ hsys
  have hsysf : Sos.historyRadius β ≤ cf * flatTorusSystole n Θ₁ Θ₂ := hsys.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hsysg : Sos.historyRadius β ≤ cg * flatTorusSystole n Θ₁ Θ₂ := hsys.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  constructor
  · intro z P hconn hc
    exact markedWitnessFamily_mono (le_max_left Cf Cg) hβ (hfat n Θ₁ Θ₂ φ hsysf z P hconn hc)
  · intro D hD hbad
    have hw := hgeom n Θ₁ Θ₂ φ D hD _ _ _ hR hL hBL hsysg hbad
    have hBnonneg : 0 ≤ Sos.historyBudget β := by unfold Sos.historyBudget; positivity
    have hDcard : (1 : ℝ) ≤ D.card := by exact_mod_cast Finset.card_pos.mpr hD.1
    have hsize : Sos.historyBudget β ≤
        (periodicFootprintWitness φ D (Sos.historyLength β) (Sos.historyRadius β) hR).card := by
      exact (le_mul_of_one_le_right hBnonneg hDcard).trans
        (hbad.trans (Nat.cast_le.mpr (Finset.card_le_card hw.contains)))
    have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    have hmem := TiltedIsing.Impl.RG.PeriodicStackWitnessConclusion.mem_markedWitnessFamily
      hw hsize hCg.le hβ hφ φ.matching φ.matching_agreement
    exact markedWitnessFamily_mono (le_max_right Cf Cg) hβ hmem

/-- The `it:rg-marked` check for the six-class physical family (§6.2.3 [`sec:hmsos-rooting`]). The fixed enlarged witness constant is shared with both containments from
`markedWitnessFamily_complete`. Constants are fixed before the compact slope set. For each
sufficiently large `β`, the explicit period threshold ensures the volume condition of
`markedUnionEnvelopes_physical`; the conclusion is the full physical six-class envelope for
every admissible diagonal period, reference, root and size.
-/
theorem hmsosRgInput_checkMarked :
    ∃ (Kmark cW : ℝ), 1 ≤ Kmark ∧ 0 < cW ∧
      (∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
          historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ →
          (∀ (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
            (P : Finset (PeriodicTile n Θ₁ Θ₂)),
            ((honeycombTorus n Θ₁ Θ₂).induce
              (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
            periodicMixedFatCoefficient φ z (Sos.historyBudget β) (Sos.historyLength β)
              (Sos.historyRadius β) (Sos.historyThinThreshold β) hR P ≠ 0 →
            periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily Kmark β n Θ₁ Θ₂) ∧
          (∀ D : Finset (TransverseTorus n Θ₁ Θ₂), PeriodicSupportConnected D →
            periodicFootprintBad φ (Sos.historyBudget β) D →
            periodicTilePattern n Θ₁ Θ₂
              (periodicFootprintWitness φ D (Sos.historyLength β) (Sos.historyRadius β) hR) ∈
                markedWitnessFamily Kmark β n Θ₁ Θ₂)) ∧
      ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
        ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β, ∃ n₀ : ℕ,
          ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
            (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
            ∀ (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
              (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
              PeriodicMarkedEnvelopeConclusion Kmark β c (ε β) ρ hR root s := by
  obtain ⟨Kmark, cW, hKmark, hcW, hfamily⟩ :=
    hmsosRgInput_markedWitnessFamily_complete
  have hKmark_nonneg : 0 ≤ Kmark := le_trans (by norm_num) hKmark
  obtain ⟨c, η, ε, hc, hη, hε, hphysical⟩ :=
    markedUnionEnvelopes_physical Kmark hKmark_nonneg
  refine ⟨Kmark, cW, hKmark, hcW, hfamily, c, η, ε, hc, hη, hε, ?_⟩
  intro K hK
  filter_upwards [hphysical] with β hβ
  obtain ⟨hR, hβ⟩ := hβ
  refine ⟨hR, ⌈3 * historyRadius β / η⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn hslopes ρ root s
  apply hβ n Θ₁ Θ₂ ρ root s
  have hceil : 3 * historyRadius β / η ≤ (⌈3 * historyRadius β / η⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hηn : historyRadius β ≤ η * ((n : ℝ) / 3) := by
    have hraw : historyRadius β * 3 ≤ η * (n : ℝ) := by
      have hncast : (⌈3 * historyRadius β / η⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ η from hη.le)
      rw [div_mul_cancel₀ _ hη.ne'] at hmul
      nlinarith
    nlinarith
  exact hηn.trans (mul_le_mul_of_nonneg_left
    (checkMarked_flatTorusSystole_lower_bound n Θ₁ Θ₂) hη.le)

/-!
## Statement — `thm:history-rg-input#check-marked`

Lean statement, verbatim:

```lean
theorem hmsosRgInput_checkMarked :
    ∃ (Kmark cW : ℝ), 1 ≤ Kmark ∧ 0 < cW ∧
      (∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂),
          historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ →
          (∀ (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
            (P : Finset (PeriodicTile n Θ₁ Θ₂)),
            ((honeycombTorus n Θ₁ Θ₂).induce
              (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
            periodicMixedFatCoefficient φ z (Sos.historyBudget β) (Sos.historyLength β)
              (Sos.historyRadius β) (Sos.historyThinThreshold β) hR P ≠ 0 →
            periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily Kmark β n Θ₁ Θ₂) ∧
          (∀ D : Finset (TransverseTorus n Θ₁ Θ₂), PeriodicSupportConnected D →
            periodicFootprintBad φ (Sos.historyBudget β) D →
            periodicTilePattern n Θ₁ Θ₂
              (periodicFootprintWitness φ D (Sos.historyLength β) (Sos.historyRadius β) hR) ∈
                markedWitnessFamily Kmark β n Θ₁ Θ₂)) ∧
      ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
        ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β, ∃ n₀ : ℕ,
          ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
            (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
            ∀ (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
              (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
              PeriodicMarkedEnvelopeConclusion Kmark β c (ε β) ρ hR root s
```

* Compact positive physical slopes: `K` and `CompactPositiveSlopes K`.
* Common enlarged witness constant: `Kmark` and its lower bound `1 ≤ Kmark` occur first;
  `cW > 0` is the common systole scale in the next clause. The two membership conclusions use
  the same `Kmark`, matching `markedWitnessFamily_complete`.
* Coefficient-pattern containment: the first inner `∀ z P` clause states that every connected
  pattern with nonzero mixed fat coefficient belongs to `markedWitnessFamily Kmark ...`.
* Reconstruction containment: the following `∀ D` clause places each bad-footprint witness in
  the same family with the same constant.
* Compact positive physical slopes: `K : Set (ℝ × ℝ)` and `CompactPositiveSlopes K`.
* Inverse temperature and period quantifiers: `∀ᶠ β : ℝ in atTop`, then `n₀`, then all
  `n Θ₁ Θ₂` satisfying `n₀ ≤ n` and the stated slope membership.
* Six-class marked condition: `PeriodicMarkedEnvelopeConclusion`, supplied by
  `markedUnionEnvelopes_physical Kmark` for the physical family defined from the six witness
  classes.
* Uniform constants before the slope set: `c`, `η`, and `ε`, with positivity and convergence
  clauses; the witness-size multiplier in the conclusion is `Kmark`.
* The volume condition used in the proof is implied by the period threshold and
  `(n : ℝ) / 3 ≤ flatTorusSystole n Θ₁ Θ₂`.
* The coefficient estimates come from the marked physical envelope proof; they are prior to and
  independent of the RG conclusions (source §6.2.3 [`sec:hmsos-rooting`]).
* Source: §6.2.3 [`sec:hmsos-rooting`]; graph node
  `thm:history-rg-input#check-marked`.

-/

end TiltedIsing.Impl.RG

end
