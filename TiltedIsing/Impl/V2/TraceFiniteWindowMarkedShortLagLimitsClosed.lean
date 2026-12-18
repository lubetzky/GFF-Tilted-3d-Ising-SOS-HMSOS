-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowMarkedShortLagLimitsClosed
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap
public import TiltedIsing.Impl.V2.TraceFiniteWindowSignedShellRatioTransportedFromPassages

public import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits

public import TiltedIsing.Impl.RG.FiniteWindowMarkedTransportedLimits

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages

import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected

import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected

public section

open Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Height

open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1 GMT20Parameters

/-- Trace selection variant of the declaration at `FiniteWindowMarkedShortLagLimitsClosed.lean`. -/
theorem packet9OccurrenceRowsM_and_transportedShellLimits_on_shortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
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
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨σ,hσ,hPhysical⟩ := packet9UVPhysicalBall_on_vacuumPacket sel.P
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  obtain ⟨dReg,hdReg,hReg⟩ := selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall
    sel.P D₀ ε C r hε hsmall hC hr hFlat hσ
    (fun i {L} hPos hSide => hPhysical i (L := L) hPos hSide Fin.elim0 Fin.elim0)
  obtain ⟨dVac,hdVac,hVac⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    sel.P D₀ C r dZ hC hr hdZ hFlat Z hCut hPeriod hNative
  obtain ⟨d,hd,hPlane⟩ := selectedP267OccurrenceRowsM_and_planeLimits_of_flatBeta_and_readGuards
    sel.P D₀ ε C r dZ hε hsmall hC hr hdZ hFlat Z hCut hPeriod hNative hσ hPhysical
    (fun i g hg {_} hm J {r} hJ => (hBallUV i g hg hm J r hJ).1) hdReg hdVac hReg hVac
  refine ⟨min d dZ,lt_min hd hdZ,Z,?_,?_,?_⟩
  · intro i g hg
    exact hCut i g (hg.trans_le (min_le_right ..))
  · intro i g hg
    exact hPeriod i g (hg.trans_le (min_le_right ..))
  · intro i g hg D
    have hgZ := hg.trans_le (min_le_right ..)
    obtain ⟨hRows,hRead⟩ := hPlane i g (hg.trans_le (min_le_left ..))
    refine ⟨hRows,?_,?_⟩
    · intro m hm J r hJ
      exact ⟨hRead hm J hJ,(hBallUV i g hgZ hm J r hJ).1⟩
    · intro c
      refine ⟨packet9StagedTransportedShellLimits_of_occurrenceRowsM D g c
        (Z i g) (hPeriod i g hgZ) hRows (hBallUV i g hgZ), ?_⟩
      intro m hm ε R S a ha k
      exact packet9TransportedRatioBall_of_fourierSupported D g c
        (fun hm J r hJ => (hBallUV i g hgZ hm J r hJ).1) hm ha k

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
