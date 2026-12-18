-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPretrim
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf

import TiltedIsing.Impl.RG.JetKernelTrimming
import Mathlib.Tactic

/-! # Occurrences of the actual marked unary contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- The canonical contracted self address has only residual entry
marks. Its spanning tree on a single child has no lines. -/
theorem wickMarkedRootIndex_self_isEntry (z : JetKernelOneStepCanonicalSelfIndex)
    (i : WickMarkedRootIndex z.datum.family) :
    ∃ o, i.2.2 = Sum.inr o := by
  have ht := wickSpanningTrees_card i.1.1.property
  have he : i.1.1.val.toList.length = 0 := by
    simp only [Fintype.card_fin] at ht
    rw [Finset.length_toList]
    omega
  rcases i with ⟨h, α, o | o⟩
  · have hn := o.isLt
    dsimp only at he
    omega
  · exact ⟨o, rfl⟩

private theorem wickMarkedRoot_zero_of_child_zero_at_degree
    {p : Fin 2 → ℝ × ℝ} {q m : ℕ}
    (d : GaussianOccurrenceFamily (Fin 1) (q + q + m))
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ)
    (mask : (i : Fin 1) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : JetKernel p) (i : WickMarkedRootIndex d)
    (hK : ∀ a x, K.value (d.words 0).length a x = 0) :
    wickMarkedRoot g dg s ζ d mask (fun _ => K) i = JetKernel.zero p := by
  cases m with
  | zero => rfl
  | succ n =>
    have hcoef : wickSineMarkedCompleteCoefficient d i.1 g dg s i.2.2 mask
        (fun _ => K) i.2.1 = 0 := by
      funext x
      unfold wickSineMarkedCompleteCoefficient
      refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
      intro u
      dsimp only
      split_ifs
      · unfold wickSineMarkedCompleteRow jetKernelOneStepInputProduct
        apply mul_eq_zero_of_left
        apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1))
        simp only [jetKernelOneStepMaskedInput, JetKernel.rescaleJets, hK, mul_zero, ite_self]
      · rfl
    unfold wickMarkedRoot wickMarkedCoefficientKernel
    apply JetKernel.ofRelative_eq_zero
    intro k a x
    by_cases hk : k = n
    · subst k
      simp [hcoef]
    · simp [hk]

/-- A quadratic endpoint or local leaf contributes zero to a contracted
unary root, including at a selected residual entry. The self index
has positive pair count and at least two retained fields. -/
theorem wickMarkedRoot_self_eq_zero_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (z : JetKernelOneStepCanonicalSelfIndex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ) (K : JetKernel p)
    (hK : ∀ n : ℕ, 2 < n → ∀ a x, K.value n a x = 0)
    (i : WickMarkedRootIndex z.datum.family) :
    wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) i = JetKernel.zero p := by
  apply wickMarkedRoot_zero_of_child_zero_at_degree
  apply hK
  have ht := z.datum.total_degree
  simp only [Fin.sum_univ_one] at ht
  rw [z.datum.length]
  have hq := z.pairs_pos
  have hn : 2 ≤ z.datum.external := z.datum.nonconstant
  omega

end TiltedIsing.Impl.RG.Packet3
