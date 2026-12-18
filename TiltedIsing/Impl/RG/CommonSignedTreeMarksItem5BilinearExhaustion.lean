-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exhaustion of the carry-subtracted source probe -/

public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The moving relative probe has the production limit once the completed
contracted coefficient converges under a summable exterior majorant.
Subtract the input in the same units before the fixed outgoing division. -/
theorem tendsto_centeredBilinearIncrement_of_dominated
    (B : Item5PrimitivePrefix D) (j : ℕ) (hz : (B.history 0).2 = 0)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
    let y (x : Fin 2 → Pt) := fun i => x i + anchor e
    let row (F : Item5Cutoff) (x : Fin 2 → Pt) :=
      jetKernelOneStepAlternating
        ((B.centeredPrefix F.1 j).unalternated (j := j) (fun i => B.history i.val) (B.source j)
          (F.1.lattice j) (B.paired j) [e] 2) l (y x)
    let carry (x : Fin 2 → Pt) := B.sourcePrepared j [e] 2 l (y x)
    let out (x : Fin 2 → Pt) := orderedField (B.paired j) (B.sourcePrepared j) [e] 2 l (y x)
    Summable carry →
    (∀ x, Tendsto (fun F => row F x) Item5Cutoff.exhaustion (𝓝 (out x - carry x))) →
    ∀ (A : (Fin 2 → Pt) → ℝ), Summable A → (∀ x, 0 ≤ A x) →
      (∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion, ∀ x ∈ F.2, ‖row F x‖ ≤ A x) →
      Tendsto (fun F : Item5Cutoff => B.centeredBilinearIncrement F.1 F.2 j e v w)
        Item5Cutoff.exhaustion (𝓝 (B.bilinearIncrement j e v w)) := by
  intro l y row carry out hcarry hrow A hA hA₀ hdom
  let exhaustionNeBot := Item5Cutoff.exhaustion_neBot
  let f (F : Item5Cutoff) := (↑F.2 : Set (Fin 2 → Pt)).indicator (row F)
  have hf (x : Fin 2 → Pt) : Tendsto (fun F => f F x) Item5Cutoff.exhaustion
      (𝓝 (out x - carry x)) :=
    (hrow x).congr' ((tendsto_atTop.mp Item5Cutoff.tendsto_probe {x}).mono fun F hF =>
      (Set.indicator_of_mem (show x ∈ (↑F.2 : Set (Fin 2 → Pt)) from
        hF (Finset.mem_singleton_self x)) _).symm)
  have hb : ∀ᶠ F in Item5Cutoff.exhaustion, ∀ x, ‖f F x‖ ≤ A x := by
    filter_upwards [hdom] with F hF x
    by_cases hx : x ∈ F.2
    · simpa only [f, Set.indicator_of_mem (show x ∈ (↑F.2 : Set (Fin 2 → Pt)) from hx)]
        using hF x hx
    · simpa only [f, Set.indicator_of_notMem (show x ∉ (↑F.2 : Set (Fin 2 → Pt)) from hx),
        norm_zero] using hA₀ x
  have hchange : Summable (fun x => out x - carry x) :=
    .of_norm_bounded hA fun x => le_of_tendsto (hf x).norm (hb.mono fun _ h => h x)
  have hout : Summable out := by
    simpa only [sub_add_cancel] using hchange.add hcarry
  have hlimit := (tendsto_tsum_of_dominated_convergence hA hf hb).div_const (1 + B.outgoing j)
  have hprod : tsum (fun x => out x - carry x) / (1 + B.outgoing j) = B.bilinearIncrement j e v w := by
    rw [hout.tsum_sub hcarry, bilinearIncrement, bilinearRead, B.sourceCarry_eq_input_read j hz,
      item5_bilinearSymbol_zero, item5_bilinearSymbol_zero]
  rw [hprod] at hlimit
  refine hlimit.congr fun F => ?_
  change (∑' x, f F x) / (1 + B.outgoing j) = (∑ x ∈ F.2, row F x) / (1 + B.outgoing j)
  rw [sum_eq_tsum_indicator]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
