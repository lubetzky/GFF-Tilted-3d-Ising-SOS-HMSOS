-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHistoryBudgets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMarkedPreparation
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferenceGenerated
import Mathlib.Tactic

/-! # Extending the incoming budget from the ordinary preparations -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal

/-- The two prepared ordinary bounds and the latest ratio and quartic
guards suffice to advance the incoming budget on the same history.
The previous budget supplies untrimmed finiteness and the marked
sectors, so the statement needs no torus scalar estimate. -/
theorem incomingBudgets_through_of_preparations_and_referenceBounds :
    ∃ κCap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (K : PosWord → Raw) (k J : ℕ) {κ ρ c₁ cΓ cP η ε x : ℝ},
      0 < κ → κ ≤ κCap → 0 < ρ → 0 ≤ c₁ → 0 < cΓ →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 → 0 < x → 2*(c₁/cΓ)*x < 1 →
      IncomingHistoryControls A V K κ ρ c₁ cΓ cP η ε →
      (∀ j ≤ k, IncomingBudget A V K κ ρ c₁ cΓ η ε j) →
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let H := PhysicalT2BulkHistory.prescription A V
      let s := infraredScale D.shell
      (∀ j, k ≤ j → j < J → ‖H.normalization j-1‖ ≤ η ∧
        ‖(H.localCoefficients (j+1)).quartic‖ ≤ ε) →
      (∀ j, k ≤ j → j < J →
        (PhysicalT2BulkHistory.input A V (j+1)).normAt κ ρ (s (j+1)) < ENNReal.ofReal x ∧
        (sourceRGSampledSourceFreeInput D g H V (j+1)).normAt κ ρ (s (j+1)) ≤ ENNReal.ofReal x) →
      ∀ j ≤ J, IncomingBudget A V K κ ρ c₁ cΓ η ε j := by
  obtain ⟨κCap, hκCap, hMarked⟩ := positiveSectors_succ_of_incomingBudget_at_fixedWeight
  refine ⟨κCap, hκCap, ?_⟩
  intro A V K k J κ ρ c₁ cΓ cP η ε x hκ hκCap' hρ hc₁ hcΓ hGram hx hSmall
    hHistory hBase D g H s hReference hPrepared
  have step (j : ℕ) (hkj : k ≤ j) (hjJ : j < J)
      (hIn : IncomingBudget A V K κ ρ c₁ cΓ η ε j) :
      IncomingBudget A V K κ ρ c₁ cΓ η ε (j+1) := by
    obtain ⟨hRatio, hQuartic⟩ := hReference j hkj hjJ
    obtain ⟨hNative, hSampled⟩ := hPrepared j hkj hjJ
    obtain ⟨hShell, ⟨P⟩, _, hDiv⟩ := hHistory.shell j hIn
    have hReserve :
        (2*‖PhysicalT2BulkHistory.divisor A V j‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
      linarith only [jetSharp_normalization_reserve _ hDiv, hGram]
    obtain ⟨_, _, _, hNorm, hNorm'⟩ :=
      untrimmedNorms_succ_of_incomingBudget A V K j hρ hDiv hReserve hShell hIn
    refine incomingBudget_of_norms_and_positiveSectors A V K (j+1) hρ.le hx hSmall
      ?_ (hNorm.trans_lt ENNReal.ofReal_lt_top) (hNorm'.trans_lt ENNReal.ofReal_lt_top)
      hNative hSampled ?_
    · intro a
      refine Fin.lastCases ?_ (fun b => ?_) a
      · constructor
        · change ‖KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1‖ ≤ η
          change ‖1 + KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1 - 1‖ ≤ η at hRatio
          simpa only [add_sub_cancel_left] using hRatio
        · exact hQuartic
      · have hCast : (PhysicalT2BulkHistory.state A V (j+1)).1 b.castSucc =
            (PhysicalT2BulkHistory.state A V j).1 b :=
          KernelChart.referenceAdvance_castSucc (physicalKernelChart A false) _
            (PhysicalT2BulkHistory.state A V j) b
        rw [hCast]
        exact hIn.1 b
    · intro m hm typ
      exact hMarked A V K j hκ hκCap' hρ hc₁ hcΓ hGram hDiv P (hHistory.covariant j) hIn hm typ
  intro j hjJ
  induction j with
  | zero => exact hBase 0 (Nat.zero_le _)
  | succ j ih =>
      by_cases h : j+1 ≤ k
      · exact hBase (j+1) h
      · exact step j (by omega) hjJ (ih (Nat.le_of_succ_le hjJ))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
