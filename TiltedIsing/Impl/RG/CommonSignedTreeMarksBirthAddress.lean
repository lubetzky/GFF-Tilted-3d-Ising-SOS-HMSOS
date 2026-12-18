-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixRestriction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointAction

import Mathlib.Tactic

/-! # Inherited addresses with a distinguished birth label -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private def markBirthEmbedding {A : Type} (M : A → Type) (a : A) : M a ↪ Sigma M :=
  ⟨Sigma.mk a, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

/-- An inherited marked step can be grouped by the distinguished child's
birth label. The other children, including repeated occurrences of the
same label, stay in their original ordered slots. -/
def SingleMarkStepIx.splitBirth (I : Type) {A : Type} (M : A → Type) :
    SingleMarkStepIx I (Sigma M) ≃ (a : A) × SingleMarkStepIx I (M a) where
  toFun
    | .inl ⟨a, i⟩ => ⟨a, .inl i⟩
    | .inr (.inl ⟨d, a, i⟩) => ⟨a, .inr (.inl (d, i))⟩
    | .inr (.inr ⟨r, d, i, ⟨a, t⟩, b⟩) => ⟨a, .inr (.inr ⟨r, d, i, t, b⟩)⟩
  invFun v := SingleMarkStepIx.mapMarked (markBirthEmbedding M v.1) v.2
  left_inv v := by
    rcases v with ⟨a, i⟩ | (⟨d, a, i⟩ | ⟨r, d, i, ⟨a, t⟩, b⟩) <;> rfl
  right_inv v := by
    rcases v with ⟨a, i | (⟨d, i⟩ | ⟨r, d, i, t, b⟩)⟩ <;> rfl

/-- The birth-label equivalence preserves the actual prepared
single-child replacement including its covariance and factorial. -/
theorem KernelChart.markedStep_term_splitBirth
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {A : Type} {M : A → Type} (K : (a : A) → M a → JetKernel D.p)
    (u : SingleMarkStepIx R.Ix (Sigma M)) :
    let v := SingleMarkStepIx.splitBirth R.Ix M u
    D.sineMarkedStep H R (fun a : Sigma M => K a.1 a.2) u =
      D.sineMarkedStep H R (K v.1) v.2 := by
  intro v
  let e := SingleMarkStepIx.splitBirth R.Ix M
  have h := D.markedStep_term_mapMarked H R (markBirthEmbedding M v.1)
    (fun a : Sigma M => K a.1 a.2) v.2
  have he : SingleMarkStepIx.mapMarked (markBirthEmbedding M v.1) v.2 = u :=
    e.symm_apply_apply u
  rw [he] at h
  exact h.symm

/-- Extending the observation by one shell propagates the old output
through its fixed trim and keeps the original birth label. -/
theorem KernelChart.markedActionSuffix_succ_inherited
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (n : ℕ) :
    let F := (D.markedActionSuffix V h k K n).map (D.rem (k + n + 1))
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    D.markedActionSuffix V h k K (n + 1) =
      ⟨SingleMarkStepIx R.Ix F.Ix, D.sineMarkedStep H R F.term⟩ := by
  dsimp only
  rw [D.markedActionSuffix_map_rem]
  rfl

end TiltedIsing.Impl.RG.Packet3
