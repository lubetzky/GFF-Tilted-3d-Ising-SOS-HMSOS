-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPatternBridge

/-! # Rooted thin count for the HMSOS RG input

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. Count connected RG patterns themselves;
references and decompositions never occur as counted labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgInputThinCountVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance hmsosRgInputThinCountTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The animal count bounds any subfamily of connected partial matchings
on a physical RG torus, including the nonzero canonical thin family. -/
theorem hmsosRgRootedPatternCount (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (family : RGTorusPattern T → Prop) :
    (rgTorusRootedPatterns T root s family).ncard ≤ 729 ^ s := by
  let f : rgTorusRootedPatterns T root s family →
      rootedPeriodicMarkedSupports (fun _ => 1) (rgQuotientVertexEquiv hL root) s := fun P =>
    ⟨hmsosRgPattern T n Θ₁ Θ₂ hL P.1.1,
      hmsosRgPattern_black T n Θ₁ Θ₂ hL _,
      (hmsosRgPattern_card T n Θ₁ Θ₂ hL _).trans P.2.1,
      hmsosRgPattern_matching T n Θ₁ Θ₂ hL _ P.1.2.2.1,
      hmsosRgPattern_connected T n Θ₁ Θ₂ hL P.1,
      by rw [hmsosRgPattern_support]; exact Finset.mem_image.mpr ⟨root,P.2.2.2,rfl⟩,
      one_ne_zero⟩
  have hi : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact hmsosRgPattern_injective T n Θ₁ Θ₂ hL
      (congrArg (fun U : rootedPeriodicMarkedSupports (fun _ => 1)
        (rgQuotientVertexEquiv hL root) s => U.1) h)
  haveI : Finite (rootedPeriodicMarkedSupports (fun _ => (1 : ℝ))
      (rgQuotientVertexEquiv hL root) s) := by
    unfold rootedPeriodicMarkedSupports
    infer_instance
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f hi).trans
    (rootedPeriodicMarkedSupports_count _ _ _)

/-- `thm:history-rg-input#thin-count`, §4 [`sec:model-grassmann`]. One absolute rooted-count
constant works for the actual canonical thin coefficients, on the generic
RG pattern carrier, uniformly in temperature, periods and compact slopes. -/
theorem hmsosRgInput_thinCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
        (β : ℝ) (hR : 2 ≤ historyRadius β)
        (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ),
      (rgTorusRootedPatterns T root s (fun P =>
        (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).Finite ∧
      (rgTorusRootedPatterns T root s (fun P =>
        (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).ncard ≤ C₀ ^ s := by
  refine ⟨729,by norm_num,?_⟩
  intro K hK β hR T n Θ₁ Θ₂ hL root s
  exact ⟨Set.toFinite _,hmsosRgRootedPatternCount T n Θ₁ Θ₂ hL root s _⟩

end
end TiltedIsing.Impl.RG

/-!
## Statement — `thm:history-rg-input#thin-count`

```lean
theorem hmsosRgInput_thinCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
        (β : ℝ) (hR : 2 ≤ historyRadius β)
        (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ),
      (rgTorusRootedPatterns T root s (fun P =>
        (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).Finite ∧
      (rgTorusRootedPatterns T root s (fun P =>
        (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).ncard ≤ C₀ ^ s
```

* Compact slope range: `K`, `hK`; the bound is uniform even without a slope restriction on the periods.
* Sufficiently large temperature and volume: the stronger bound holds for every `β` with defined scales and all positive periods.
* Actual canonical thin coefficient: `(hmsosRgCoefficientParts ... P).2.1 ≠ 0`.
* Root and size: `rgTorusRootedPatterns T root s` uses triangle incidence and the number of lozenges.
* One constant before all parameters: `∃ C₀`, chosen to be 729.
* Number of distinct patterns: `.Finite` and `.ncard ≤ C₀ ^ s`; no reference labels are counted.
* RG carrier: `RGTorusPattern T`, using the inverse carrier map and its size/support preservation.

-/
