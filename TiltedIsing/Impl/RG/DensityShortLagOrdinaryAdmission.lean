-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The ordinary endpoint and the old-unit table suffice for admission
when the positive source endpoint and local source table are erased. -/
theorem withoutSources_admissible_of_ordinary_table {D : KernelChart}
    (X : Item5PrescribedExpansion D) {κ b ρ Cend Cz Cs c₁ cΓ M δ : ℝ} {J : ℕ}
    (hCs : 0 ≤ Cs) (hZero : (X.history 0).2 = 0)
    (hOrd : wickJoinedNormAt X.ordinary κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (hTable : ∀ j ≤ J, ‖(X.history j).1‖ ≤ δ ∧ ‖(X.history j).2‖ ≤ Cz * δ ^ 2 ∧
      ‖X.outgoing j‖ ≤ Cz * δ ^ 2 ∧ D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M) :
    X.withoutSources.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ 0 J := by
  have hWords : Item5Expansion.positiveWords (0 : PosWord → Raw) = 0 := by
    funext e
    cases e <;> rfl
  refine ⟨hZero, hOrd, ?_, ?_, ?_, ?_, ?_⟩
  · simp [withoutSources, SourceLaw]
  · intro m e π
    rfl
  · simp [withoutSources, SourceTranslation]
  · simp [withoutSources, hWords, item5EndpointMass, jointSectorMass]
  · intro j hj
    obtain ⟨hQuartic, hRatio, hOut, hShell⟩ := hTable j hj
    refine ⟨hQuartic, hRatio, hOut, ?_, hShell⟩
    intro e v w
    simpa [withoutSources] using hCs

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
