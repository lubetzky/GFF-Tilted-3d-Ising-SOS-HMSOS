-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarFatness
public import TiltedIsing.Impl.Lozenge.GeometryMixedRootedEntropy

/-! # Geometry and entropy of the fat mixed coefficient

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The family consists of actual lozenge sets, with
reference tilings and defect decompositions existentially quantified.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Source rooted fat patterns, without reference or decomposition
multiplicity (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def rootedMixedFatPatterns (β : ℝ) (hR : 2 ≤ historyRadius β)
    (root : HexVertex) (s : ℕ) : Set (Finset (Sym2 HexVertex)) :=
  {Q | root ∈ lozengePatternSupport Q ∧
    ∃ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
      P.card = s ∧ sixUnionUnorderedPattern P = Q ∧ mixedFatCoefficient φ β hR P ≠ 0}

/-- The same scales in the history and geometric APIs. -/
theorem mixedHistoryBudget_eq (β : ℝ) : historyBudget β = witnessBudget β := by
  unfold historyBudget witnessBudget witnessPowerScale
  rw [Real.sqrt_eq_rpow]

/-- The common geometric error, the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
def mixedFatGeometryError (C β : ℝ) : ℝ :=
  48 / historyRadius β + 32 * (historyThinThreshold β + C * historyLength β / historyBudget β)

/-- Geometric fatness errors tend to zero at the source history scales. -/
theorem mixedFatGeometryError_tendsto (C : ℝ) :
    Tendsto (mixedFatGeometryError C) atTop (𝓝 0) := by
  have hw := (witnessEntropyRate_tendsto C 1).2.1
  have hd := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 32
  convert hw.add hd using 1
  · funext β
    dsimp [mixedFatGeometryError, witnessFatnessError, witnessDelta, historyThinThreshold,
      historyRadius, historyLength, witnessRadius, witnessLength, witnessPowerScale]
    rw [mixedHistoryBudget_eq]
    ring
  · simp

/-- `prop:mixed-envelopes#fat-geometry-entropy`, the proof of Proposition 3.12 [`prop:mixed-envelopes`].
A single vanishing error controls the geometry and the rooted family
of every pattern with nonzero fat coefficient. -/
theorem mixedEnvelopes_fatGeometryEntropy :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        mixedFatCoefficient φ β hR P ≠ 0 →
        historyBudget β ≤ P.card ∧
        IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε β * s) := by
  obtain ⟨C,hC,hgeom⟩ := mixedEnvelopes_planarSimultaneousSixClass
  obtain ⟨D,hD,hcount⟩ := mixedRootedSixUnions_entropy C hC
  let ε := fun β => |mixedRootedEntropyRate C D β| + |mixedFatGeometryError C β| + Real.exp (-β)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h₁ := (mixedRootedEntropyRate_tendsto C D).abs
    have h₂ := (mixedFatGeometryError_tendsto C).abs
    simpa only [ε, abs_zero, add_zero] using (h₁.add h₂).add Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨ε,hεlim,?_⟩
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [hgeom,hcount,eventually_gt_atTop (0 : ℝ),
    hd.eventually (eventually_lt_nhds zero_lt_one)] with β hgeom hcount hβ hd
  obtain ⟨hR,hgeom⟩ := hgeom
  have hε : 0 < ε β := by dsimp [ε]; positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  have hδ : 0 ≤ historyThinThreshold β + C * historyLength β / historyBudget β := by
    unfold historyThinThreshold historyLength historyBudget
    positivity
  have hfat (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex))
      (hc : mixedFatCoefficient φ β hR P ≠ 0) :
      historyBudget β ≤ P.card ∧
      ∃ p : SixUnionPresentation (historyRadius β)
        (historyThinThreshold β + C * historyLength β / historyBudget β)
        (C * historyRadius β ^ 2 / historyLength β) P.card,
        p.tiles = P := by
    obtain ⟨F,hF,hgood⟩ := mixedFatCoefficient_exists_summand φ β hR P hc
    exact ⟨planarMixedFat_size φ β hR P F hF hd hgood,
      by obtain ⟨_,p,_,hp,_⟩ := hgeom φ P F hF hgood; exact ⟨p,hp⟩⟩
  refine ⟨hR,hε,hr,?_,?_⟩
  · intro φ P hc
    obtain ⟨hsize,p,hp⟩ := hfat φ P hc
    refine ⟨hsize,?_⟩
    have hh := p.isFat hR hδ
    rw [hp] at hh
    apply hh.mono_error
    change mixedFatGeometryError C β ≤ ε β
    have he := le_abs_self (mixedFatGeometryError C β)
    dsimp [ε]
    linarith [abs_nonneg (mixedRootedEntropyRate C D β), Real.exp_pos (-β)]
  · intro root s
    by_cases hs : historyBudget β ≤ (s : ℝ)
    · have hs' : witnessBudget β ≤ (s : ℝ) := by rwa [← mixedHistoryBudget_eq]
      obtain ⟨hf,hb⟩ := hcount s root hs'
      have hsub : rootedMixedFatPatterns β hR root s ⊆
          rootedSixUnionPatterns (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
            (witnessKappa C β) s root := by
        rintro Q ⟨hroot,φ,P,hsize,hPQ,hc⟩
        obtain ⟨_,p,hp⟩ := hfat φ P hc
        refine ⟨hroot,?_⟩
        have hh : ∃ q : SixUnionPresentation (historyRadius β)
            (historyThinThreshold β + C * historyLength β / historyBudget β)
            (C * historyRadius β ^ 2 / historyLength β) P.card, q.tiles = P := ⟨p,hp⟩
        rw [hsize] at hh
        have hh' : ∃ q : SixUnionPresentation (witnessRadius β)
            (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
            (witnessKappa C β) s, q.tiles = P := by
          rw [mixedHistoryBudget_eq β] at hh
          exact hh
        obtain ⟨q,hq⟩ := hh'
        exact ⟨q,(congrArg sixUnionUnorderedPattern hq).trans hPQ⟩
      refine ⟨hf.subset hsub,?_⟩
      apply (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hf)).trans
      apply hb.trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [ε]
      linarith [le_abs_self (mixedRootedEntropyRate C D β), abs_nonneg (mixedFatGeometryError C β),
        Real.exp_pos (-β)]
    · have he : rootedMixedFatPatterns β hR root s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro Q ⟨_,φ,P,hsize,_,hc⟩
        exact hs (by simpa only [hsize] using (hfat φ P hc).1)
      rw [he]
      exact ⟨Set.finite_empty,by simp [Real.exp_nonneg]⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#fat-geometry-entropy`

```lean
theorem mixedEnvelopes_fatGeometryEntropy :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        mixedFatCoefficient φ β hR P ≠ 0 →
        historyBudget β ≤ P.card ∧
        IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε β * s)
```

* One common β-only error: `∃ ε`, `Tendsto ε atTop (𝓝 0)`.
* Large β: `∀ᶠ β in atTop`; the radius and positive subtype witnesses are produced internally.
* Every pattern with a fat summand: `mixedFatCoefficient φ β hR P ≠ 0`; extraction of an actual summand is proved by `mixedFatCoefficient_exists_summand`.
* Minimum size: `historyBudget β ≤ P.card`.
* Fatness: `IsFat (coveredRegion ...) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩`.
* Every rooted size: `∀ root`, `s : ℕ+`.
* Family of actual patterns: `rootedMixedFatPatterns`; references and decompositions are existential witnesses, and endpoint order is forgotten on the unordered lozenge carrier.
* No multiplicity for summands or presentations: the family is a set of actual finite lozenge sets.
* Finite rooted count and entropy: `.Finite` and `.ncard ≤ Real.exp (ε β * s)`.
* The proof constructs simultaneous classes, applies six-union enumeration, pays at most 2s choices for the specified root, and absorbs the prefactor uniformly for all s ≥ Bβ.
-/
