-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedShortLagLimitsClosed
import Mathlib.Tactic

public section

open Filter Set TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.Packet7R1
open FiniteWindow FiniteWindow.TwoRun.PlaneContract

/-- On the canonical ShortLag member, the signed occurrence rows and transported
shell limits share one coupling disc. If the chart index is inhabited, its
selected chart supplies the auxiliary cutoff used by the limit construction. -/
theorem packet9OccurrenceRowsM_and_transportedShellLimits_on_canonicalShortLag
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∃ Z,
      P267RatioCutoffPassage sel.P d Z ∧ P267RatioPeriodPassage sel.P d Z ∧
      ∀ i (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart sel.P i
        P267OccurrenceRowsM D g (Z i g) ∧
        (∀ {m : ℕ}, 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ},
          Packet9FourierSupportedIn r J →
            Packet9PlaneShellLimits D g J ∧
              ∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B) ∧
        ∀ c : Fin 3 → Bool → ℂ, Packet9StagedTransportedShellLimits D g c ∧
          ∀ {m : ℕ}, 0 < m → ∀ {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles},
            Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
              ∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g
                (fun i ω => packet9TransportedSourceR c (a i) k ω) j δ B := by
  intro ε hε hsmall hSelected F hF sel
  by_cases hne : Nonempty ((hSelected F hF).choose.weights.weights ×
      DressedSourceParameter sel.s.val sel.b)
  · obtain ⟨i₀⟩ := hne
    exact packet9OccurrenceRowsM_and_transportedShellLimits_on_shortLag hBulk hL hksw hPrinted F hF
      (packet7C3SelectedChart sel.P i₀)
  · refine ⟨1, one_pos, fun i => (hne ⟨i⟩).elim, ?_, ?_, ?_⟩ <;>
      intro i <;> exact (hne ⟨i⟩).elim

end TiltedIsing.Impl.RG.Weak51
