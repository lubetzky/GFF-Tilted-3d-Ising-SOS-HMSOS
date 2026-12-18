-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedOrder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign

/-! # Exhaustion of the ordered marked-bilinear contractions -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- For a branching datum, the actual ordered localized contraction either
vanishes or has one of the two half-scale geometries. In the absence of a
compatible history the signed cumulant is zero. A word without any labels
passing the ordered color mask has zero marked kernel (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinear_sectors_of_branching
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ} (hr : 0 < r)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) :
    let a := d.family
    let F := jetKernelOneStepNormalizedContraction a g.value
      (sourceRGRawLocalizedBilinearInput d root order U)
    let first := (a.words root).get (order 0)
    let second := (a.words root).get (order 1)
    (∀ α x, F α x = 0) ∨
    (∃ i l : Fin d.pairs,
      first = sourceBlackBlock d.pairs d.external i ∧
      second = sourceWhiteBlock d.pairs d.external l) ∨
    (∃ (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
      a.owner contracted = root ∧
      a.owner (sourceRetainedBlock d.pairs d.external slot) = root ∧
      ∃ i : Fin d.pairs,
        (first = sourceBlackBlock d.pairs d.external i ∧
          second = sourceRetainedBlock d.pairs d.external slot ∧
          contracted = sourceBlackBlock d.pairs d.external i) ∨
        (first = sourceRetainedBlock d.pairs d.external slot ∧
          second = sourceWhiteBlock d.pairs d.external i ∧
          contracted = sourceWhiteBlock d.pairs d.external i)) := by
  classical
  intro a F first second
  by_cases hh : Nonempty (JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
  · by_cases hm : ∃ α : Fin (a.words root).length → JetLeg,
        (α (order 0)).1.val % 2 = 0 ∧ (α (order 1)).1.val % 2 ≠ 0 ∧ d.mask root α
    · obtain ⟨h⟩ := hh
      obtain ⟨α, hb, hw, hmask⟩ := hm
      exact Or.inr (d.markedBilinear_wickSector_withOwners hr h root order α hmask hb hw)
    · left
      intro α x
      have hz (γ : Fin (a.words root).length → JetLeg)
          (y : Fin (a.words root).length → ℤ × ℤ) :
          sourceRGRawLocalizedBilinearInput d root order U root γ y = 0 := by
        simp only [sourceRGRawLocalizedBilinearInput, Function.update_self]
        exact ite_eq_right (fun h => hm ⟨γ, h⟩)
      have hprod (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
          jetKernelOneStepInputProduct a (sourceRGRawLocalizedBilinearInput d root order U) z = 0 := by
        unfold jetKernelOneStepInputProduct
        exact Finset.prod_eq_zero (Finset.mem_univ root) (hz _ _)
      simp only [F, jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
        hprod, zero_mul, tsum_zero, mul_zero]
  · left
    intro α x
    have : IsEmpty (JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
      not_nonempty_iff.mp hh
    have hc (C : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :
        renormalizedVertexCumulant (q := d.pairs) (n := d.external) a C = 0 := by
      rw [renormalizedVertexCumulant_eq_sum_sourceRGWickHistory a
        (fun i => (d.length i).symm ▸ d.even i)]
      exact Finset.sum_of_isEmpty _
    simp only [F, jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
      hc, mul_zero, tsum_zero]

end TiltedIsing.Impl.RG
