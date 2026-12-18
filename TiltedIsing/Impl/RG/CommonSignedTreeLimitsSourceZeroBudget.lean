-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionConclusion

import Mathlib.Tactic

/-! # The zero-source baseline on the same prescribed ordinary history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open scoped ENNReal

variable {D : KernelChart}

/-- Erase the positive endpoint and local source table. The ordinary
endpoint, history, covariance, and outgoing ratio are the original ones. -/
@[expose] noncomputable def withoutSources (X : Item5PrescribedExpansion D) :
    Item5PrescribedExpansion D :=
  { X with initial := 0, source := 0 }

/-- The zero-source baseline is admissible on the same reserve as the
original expansion. -/
theorem withoutSources_admissible_of_admissible (X : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ} (hCs : 0 ≤ Cs)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J) :
    X.withoutSources.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J := by
  obtain ⟨h₀, hOrd, _, _, _, _, hShell⟩ := hX
  have hWords : Item5Expansion.positiveWords (0 : PosWord → Raw) = 0 := by
    funext e
    cases e <;> rfl
  refine ⟨h₀, hOrd, ?_, ?_, ?_, ?_, ?_⟩
  · simp [withoutSources, SourceLaw]
  · intro m e π
    rfl
  · simp [withoutSources, SourceTranslation]
  · simp [withoutSources, hWords, item5EndpointMass, jointSectorMass]
  · intro j hj
    obtain ⟨hHist, hRatio, hOut, _, hCov⟩ := hShell j hj
    refine ⟨hHist, hRatio, hOut, ?_, hCov⟩
    intro e v w
    simp only [withoutSources, Pi.zero_apply, norm_zero]
    positivity

/-- The comparison with the zero-source baseline charges only the
positive endpoint and local source table. -/
theorem withoutSources_differenceBudget_of_admissible (X : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hEnd : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J) :
    X.withoutSources.DifferenceBudget X κ b ρ c₁ cΓ M η Cend (fun _ => Cs) J := by
  obtain ⟨_, _, _, _, _, hEndMass, hShell⟩ := hX
  refine ⟨hEnd, ?_, ?_, ?_⟩
  · simp [withoutSources, wickJoinedNormAt, JetKernel.add, JetKernel.smul]
  · have hNorm (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
        ‖item5Difference (Item5Expansion.positiveWords X.withoutSources.initial)
          (Item5Expansion.positiveWords X.initial) e n a x‖ =
        ‖Item5Expansion.positiveWords X.initial e n a x‖ := by
      cases e <;> simp [withoutSources, item5Difference, Item5Expansion.positiveWords]
    simpa only [item5EndpointMass, jointSectorMass, hNorm] using hEndMass
  · intro j hj
    refine ⟨hCs, ?_, ?_, ?_⟩
    · simpa [withoutSources] using hCs
    · intro e v w
      simpa [withoutSources] using (hShell j hj).2.2.2.1 e v w
    · intro α β _
      have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
      simp only [withoutSources, sub_self, norm_zero, zero_mul, summable_zero, tsum_zero,
        true_and]
      constructor
      · intros
        cases α <;> cases β <;> simp only [item5CenteredLegCost, Option.elim] <;> positivity
      · intros
        cases α <;> cases β <;> simp only [item5CenteredLegCost, Option.elim] <;> positivity

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
