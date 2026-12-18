-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorStatements
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerUniformShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # The bulk dictionary with common shell and input budgets -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal

/-- Shell estimates at the same weights and field coordinates as an incoming budget. -/
@[expose] def BulkShellControlAt
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (κ c₁ cΓ cP : ℝ) (j : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  let g := PhysicalT2BulkHistory.shells A V
  let t := infraredScale D.shell j
  SourceRGShellBounds D j κ c₁ cΓ (g j) ∧
    Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair (u j).1) t)
      κ t c₁ cΓ cP) ∧
    FieldUnitsAt A V j ∧ ‖PhysicalT2BulkHistory.divisor A V j - 1‖ ≤ 1/96

/-- The bulk dictionary through the contraction at shell `j`, including
the sampled slow actions and ordered rows on every supplied grid. -/
@[expose] def BulkDictionaryThrough
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw) (j : ℕ) : Prop :=
  (∀ k ≤ j+1, SlowQuotientAt A V k) ∧
  (∀ k ≤ j, FieldUnitsAt A V k ∧ ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96) ∧
  ∀ {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ), k ≤ j →
    PhysicalT2SourceCovariant A.shell.p (sourceInput A V K k) → SourceRows (E := E) G A V K k

/-- Run the bulk dictionary with explicitly shared line, Gram, field and
input budgets. -/
theorem bulkDictionary_of_budgets_and_shellControls
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw) (j : ℕ)
    {κ ρ c₁ cΓ cP η ε : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hGram : 4*(Real.sqrt cΓ/ρ) ≤ 1/4)
    (hBudget : ∀ k ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε k) :
    (∀ k ≤ j, BulkShellControlAt A V κ c₁ cΓ cP k) →
    BulkDictionaryThrough A V K j
    := by
  intro hBounds
  have hField (k : ℕ) (hk : k ≤ j) := (hBounds k hk).2.2
  have hReserve (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1/96) :
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith only [hGram,jetSharp_normalization_reserve ζ hζ]
  refine ⟨?_, hField, ?_⟩
  · have hAction (k : ℕ) (hk : k ≤ j+1) : ActionAt A V k := by
      induction k with
      | zero => exact ⟨JetKernel.LowEquivalent.refl _ _, rfl⟩
      | succ k ih =>
        have hk' : k ≤ j := Nat.le_of_succ_le_succ hk
        obtain ⟨_,hN,hS,⟨x,hx,hSmall,hIn,hIn',_⟩,_⟩ := hBudget k hk'
        have hSmall' : c₁/cΓ*x ≤ 1 := by
          rw [mul_assoc] at hSmall
          linarith
        have hζ := (hField k hk').2
        exact actionAt_succ_of_shellBounds A V k hκ hρ hx hSmall' (hReserve _ hζ)
          (hReserve 1 (by norm_num)) hζ (hBounds k hk').1 hN hS hIn hIn'
          (ih (Nat.le_of_succ_le hk))
    exact fun k hk => (hAction k hk).2
  · intro T E G k hk hCov
    obtain ⟨_,_,_,⟨x,_,hSmall,_,_,hOrd⟩,hMarked⟩ := hBudget k hk
    let P := Classical.choice (hBounds k hk).2.1
    exact sourceRows_of_inputSectorMass G A V K k hκ.le hρ hc₁ hcΓ
      (by linarith only [hGram]) hSmall P hCov (fun typ => hMarked _ typ) hOrd

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
