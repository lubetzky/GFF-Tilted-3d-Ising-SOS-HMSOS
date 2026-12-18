-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSecondBranchPrepared
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex

/-! # Branching tags on the actual receiver-three root addresses -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The carry and fast addresses of the receiving recursion retain
their printed output tags. Fresh fast addresses retain the separate
standalone tag. -/
def printedPreparedReceivedTag {I : Type} {j : ℕ} (child : I → ShellTree j) :
    I ⊕ PrintedFastIx (Unit ⊕ I) → Unit ⊕ ShellTree (j + 1)
  | .inl u => .inr (.inl (child u))
  | .inr v => printedPreparedOutputTree child (.inr v)

private def receivedBranchEquiv {I : Type} {j k : ℕ} (child : I → ShellTree j)
    (trees : Fin (k + 2) → Unit ⊕ ShellTree j) :
    {v : I ⊕ PrintedFastIx (Unit ⊕ I) // printedPreparedReceivedTag child v = .inr (.inr ⟨k, trees⟩)} ≃
      {v : ContractIx (Unit ⊕ I) // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} where
  toFun
    | ⟨.inl u, h⟩ => by
      change Sum.inr (Sum.inl (child u)) = (.inr (.inr ⟨k, trees⟩) : Unit ⊕ ShellTree (j + 1)) at h
      exact nomatch (Sum.inr.inj h)
    | ⟨.inr v, h⟩ => ⟨.inr v, h⟩
  invFun
    | ⟨.inl (.inl _), h⟩ => nomatch h
    | ⟨.inl (.inr _), h⟩ => nomatch (Sum.inr.inj h)
    | ⟨.inr v, h⟩ => ⟨.inr v, h⟩
  left_inv := by
    rintro ⟨u | v, h⟩
    · change Sum.inr (Sum.inl (child u)) = (.inr (.inr ⟨k, trees⟩) : Unit ⊕ ShellTree (j + 1)) at h
      exact nomatch (Sum.inr.inj h)
    · rfl
  right_inv := by
    rintro ⟨(_ | _) | v, h⟩
    · exact nomatch h
    · exact nomatch (Sum.inr.inj h)
    · rfl

/-- The receiver-three root tag used for the prepared child sum. -/
def printedPreparedShellThreeTag (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) :
    (printedPreparedReceivingRoots D a w z 2).Ix → Unit ⊕ ShellTree 2 :=
  printedPreparedReceivedTag (printedPreparedShellTwoTree D a w z)

/-- The signed prepared-child sum and whole-plateau equality at
receiver three, indexed by the actual recursively constructed roots. -/
theorem printedPreparedReceivingRoots_three_branchChild_hasSum_and_lowEquivalent (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r →
      (∀ l ≤ 2, |w l| < r ∧ |z l| ≤ 1 / 96) → |z 3| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 1),
      (∀ i (τ : ShellTree 0), trees i ≠ .inr (.inl τ)) →
      let P := printedPreparedReceivingRoots D a w z 2
      let s : ShellHistory 2 := fun i => (w i.val, z i.val)
      let τ : ShellTree 2 := .inr ⟨k, trees⟩
      let I := {v : P.Ix // printedPreparedShellThreeTag D a w z v = .inr τ}
      (∀ (d : ℕ) (q : Probe 3 (2 * (d + 1))),
        HasSum (fun v : I => (P.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 2, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 2 s 0 p).flatMap (prepareWord (z 3))) d γ))) ∧
      (JetKernel.tsum (fun v : I => P.term v.val)).LowEquivalent (chartCellSamplingRadius D 3)
        (printedPreparedSampledChildKernel D a 2 s (w 3) (z 3) (.inr τ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellTwo_branch_prepared_hasSum_and_lowEquivalent D
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hp hz₃ k trees htrees P s τ I
  let R := printedPreparedReceivingRoots D a w z 1
  let child := printedPreparedShellTwoTree D a w z
  let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
  let O := (R.insert (preparedParentPrintedQuarticKernel D 2 (w 2))).contract g
  let J := {v : O.Ix // printedPreparedOutputTree child v = .inr τ}
  let A (v : J) := printedPreparedReceivingRepresentative D 3
    ((O.term v.val).normalize (1 + (z 3 : ℂ)))
  let e : I ≃ J := receivedBranchEquiv child trees
  have hterm (v : I) : P.term v.val = A (e v) := by
    rcases v with ⟨u | v, h⟩
    · change Sum.inr (Sum.inl (child u)) = (.inr (.inr ⟨k, trees⟩) : Unit ⊕ ShellTree 2) at h
      exact nomatch (Sum.inr.inj h)
    · rfl
  obtain ⟨hsum, hclass⟩ := H a w z hw₀ hz₀ ha hp hz₃ trees htrees
  constructor
  · intro d q
    have h := (e.hasSum_iff.mpr (hsum d q))
    exact h.congr_fun fun v => congrArg
      (fun K : JetKernel chartCellFermi => K.lowForm (2 * d) (preparedParentCellProbe D q))
      (hterm v)
  · suffices he : JetKernel.tsum (fun v : I => P.term v.val) = JetKernel.tsum A by
      rw [he]
      exact hclass
    apply JetKernel.ext_value
    funext n α x
    change (∑' v : I, (P.term v.val).value n α x) = ∑' v : J, (A v).value n α x
    rw [← e.tsum_eq (fun v => (A v).value n α x)]
    exact tsum_congr fun v => congrArg (fun K : JetKernel chartCellFermi => K.value n α x) (hterm v)

end TiltedIsing.Impl.Reference.GMT17Printed
