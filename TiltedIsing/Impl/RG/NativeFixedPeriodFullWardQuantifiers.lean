-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFullWard
public import TiltedIsing.Impl.RG.NativeFixedPeriodCancellation
public import TiltedIsing.Impl.RG.UVProfileSampleMass
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularSource
import TiltedIsing.Impl.RG.JointConvergenceCards
import TiltedIsing.Impl.Reference.C3WardCalibration
import Mathlib.Tactic

/-! # Full Ward tests and corrected cancellation quantifiers -/

@[expose] public section

open Filter
open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference GMT20Parameters

/-- The native unit corresponding to a Boolean chirality. -/
noncomputable def packet9WardUnit (ω : Bool) : ℤˣ := if ω then 1 else -1

/-- The reference momentum chart conjugate to the selected chart. -/
noncomputable def packet9FullWardReferenceChart
    (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane := by
  let E : (ℝ × ℝ) ≃ₗ[ℝ] ReferenceSamplingPlane :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  exact ((E.symm).trans
    ((packet7C3Parameters D).chartLinearEquiv.trans E)).toContinuousLinearEquiv

/-- The reference test obtained by applying the frozen Ward calibration
after the matched momentum chart. -/
noncomputable def packet9FullWardReferenceTest
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) :
    𝓢(ReferenceSamplingPlane, ℂ) := by
  let J := packet9TransportedSourceR c a k ω
  let Q : 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9FullWardReferenceChart D) (𝓕 J)
  exact 𝓕⁻ ((-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) • Q)

/-- Fourier transport gives the sign from field-order reversal and the
frozen density calibration at the selected coupling. -/
theorem packet9FullWardReferenceTest_fourier
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool)
    (ξ : ReferenceSamplingPlane) :
    𝓕 (packet9FullWardReferenceTest D u c a k ω : ReferenceSamplingPlane → ℂ) ξ =
      (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) *
        𝓕 (packet9TransportedSourceR c a k ω : ReferenceSamplingPlane → ℂ)
          (packet9FullWardReferenceChart D ξ) := by
  let Q : 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9FullWardReferenceChart D)
      (𝓕 (packet9TransportedSourceR c a k ω))
  have hcoe : (𝓕 (packet9FullWardReferenceTest D u c a k ω) :
      𝓢(ReferenceSamplingPlane, ℂ)) =
      (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) • Q := by
    change (𝓕 (𝓕⁻ ((-packet7C3WardLabelCalibration D (u : ℂ)
      (packet9WardUnit ω)) • Q)) : 𝓢(ReferenceSamplingPlane, ℂ)) = _
    exact FourierInvPair.fourier_fourierInv_eq _
  have hfun := congrArg (fun F : 𝓢(ReferenceSamplingPlane, ℂ) =>
    (F : ReferenceSamplingPlane → ℂ)) hcoe
  have hEval := congrFun hfun ξ
  change (𝓕 (packet9FullWardReferenceTest D u c a k ω :
      ReferenceSamplingPlane → ℂ)) ξ =
        (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) * Q ξ at hEval
  have hQ : Q ξ = 𝓕 (packet9TransportedSourceR c a k ω :
      ReferenceSamplingPlane → ℂ) (packet9FullWardReferenceChart D ξ) := by
    rfl
  rw [hQ] at hEval
  exact hEval

/-- The calibrated full-Ward test has compact Fourier support. -/
theorem packet9FullWardReferenceTest_fourier_hasCompactSupport
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (k : ℕ+) (i : Fin m) (ω : Bool) :
    HasCompactSupport
      (𝓕 (packet9FullWardReferenceTest D u c (a i) k ω :
        ReferenceSamplingPlane → ℂ)) := by
  have hJ : HasCompactSupport (𝓕
      (packet9TransportedSourceR c (a i) k ω : ReferenceSamplingPlane → ℂ)) :=
    packet9TransportedSourceR_fourier_hasCompactSupport ha c k i ω
  have hcomp : HasCompactSupport
      (fun ξ : ReferenceSamplingPlane =>
        𝓕 (packet9TransportedSourceR c (a i) k ω : ReferenceSamplingPlane → ℂ)
          (packet9FullWardReferenceChart D ξ)) :=
    hJ.comp_homeomorph (packet9FullWardReferenceChart D).toHomeomorph
  rw [show (𝓕 (packet9FullWardReferenceTest D u c (a i) k ω :
      ReferenceSamplingPlane → ℂ)) =
        fun ξ => (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) *
          𝓕 (packet9TransportedSourceR c (a i) k ω :
            ReferenceSamplingPlane → ℂ) (packet9FullWardReferenceChart D ξ) from ?_]
  · show HasCompactSupport (fun ξ =>
      (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) *
        𝓕 (packet9TransportedSourceR c (a i) k ω :
          ReferenceSamplingPlane → ℂ) (packet9FullWardReferenceChart D ξ))
    exact hcomp.mul_left
  · funext ξ
    exact packet9FullWardReferenceTest_fourier D u c (a i) k ω ξ

/-- The calibrated full-Ward test still has Fourier support away from zero. -/
theorem packet9FullWardReferenceTest_fourier_awayZero
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (k : ℕ+) (i : Fin m) (ω : Bool) :
    (0 : ReferenceSamplingPlane) ∉ tsupport
      (𝓕 (packet9FullWardReferenceTest D u c (a i) k ω :
        ReferenceSamplingPlane → ℂ)) := by
  have hnot := packet9_transportedSource_fourier_zero_notMem ha c k i ω
  have hMode : Tendsto packet8ModeMomentum (𝓝 0) (𝓝 0) := by
    have hzero : packet8ModeMomentum 0 = 0 := packet8ModeMomentum.map_zero
    have h := packet8ModeMomentum.continuous.continuousAt (x := 0)
    change Tendsto packet8ModeMomentum (𝓝 0) (𝓝 (packet8ModeMomentum 0)) at h
    simpa only [hzero] using h
  have hRnot : (0 : ReferenceSamplingPlane) ∉ tsupport
      (𝓕 (packet9TransportedSourceR c (a i) k ω : ReferenceSamplingPlane → ℂ)) := by
    rw [packet9TransportedSourceR_fourier_eq, notMem_tsupport_iff_eventuallyEq]
    exact (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto hMode
  have hchart : Tendsto (packet9FullWardReferenceChart D) (𝓝 0) (𝓝 0) := by
    have hzero : packet9FullWardReferenceChart D 0 = 0 :=
      (packet9FullWardReferenceChart D).map_zero
    have h := (packet9FullWardReferenceChart D).continuous.continuousAt (x := 0)
    change Tendsto (packet9FullWardReferenceChart D) (𝓝 0)
      (𝓝 (packet9FullWardReferenceChart D 0)) at h
    simpa only [hzero] using h
  have hevent := (notMem_tsupport_iff_eventuallyEq.mp hRnot).comp_tendsto hchart
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hevent] with ξ hξ
  rw [packet9FullWardReferenceTest_fourier]
  change (-packet7C3WardLabelCalibration D (u : ℂ) (packet9WardUnit ω)) *
      𝓕 (packet9TransportedSourceR c (a i) k ω : ReferenceSamplingPlane → ℂ)
        (packet9FullWardReferenceChart D ξ) = 0
  have hξ' : 𝓕 (packet9TransportedSourceR c (a i) k ω :
      ReferenceSamplingPlane → ℂ) (packet9FullWardReferenceChart D ξ) = 0 := by
    exact hξ
  exact mul_eq_zero.mpr (Or.inr hξ')

/-- The corrected cancellation target. Its small-coupling radius is fixed
before the annular profile list, and each period threshold precedes that list.
Every real period `L ≥ 1` is included. -/
def Packet9NativeFixedPeriodCancellationAllPeriodOn
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    ‖(u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ ρ ∧
    ∀ m : ℕ, 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
      ∃ k₁ : ℕ+,
        ∀ k : ℕ+, k₁ ≤ k →
          ∀ a : Fin m → EdgeSourceProfiles,
            (ha : Packet10UniformAnnularEdgeProfiles ε R S a) →
              ∀ (L : ℝ) (hL : 1 ≤ L),
                Tendsto (fun N : ℤ => packet9FiniteCumulant D u
                  (fun i ω => packet9TransportedSourceR c (a i) k ω) L N)
                  atTop (𝓝 0)

/-- The all-period cancellation supplies the eventual-period input. Its
threshold remains before the profile list, so it can be combined with the DF
identity threshold by taking their maximum. -/
theorem packet9_nativeFixedPeriodCancellationAllPeriodOn_eventually
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hCancel : Packet9NativeFixedPeriodCancellationAllPeriodOn D u c) :
    ∀ m : ℕ, 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
      ∃ k₁ : ℕ+,
        ∀ a : Fin m → EdgeSourceProfiles,
          Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ k : ℕ+, k₁ ≤ k →
              ∀ᶠ L : ℝ in atTop,
                Tendsto (fun N : ℤ => packet9FiniteCumulant D u
                  (fun i ω => packet9TransportedSourceR c (a i) k ω) L N)
                  atTop (𝓝 0) := by
  rcases hCancel with ⟨ρ, hρ, hsmall, hAt⟩
  intro m hm ε R S
  obtain ⟨k₁, hPeriod⟩ := hAt m hm ε R S
  refine ⟨k₁, ?_⟩
  intro a ha k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  exact hPeriod k hk a ha L hL

/-- The accepted full-Ward finite-readout equality, with the finite native
vacuum explicitly nonzero on the same eventual cutoff set. -/
def Packet9NativeFixedPeriodFullWardReadoutOn
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ k₁ : ℕ+,
      ∀ k : ℕ+, k₁ ≤ k →
        ∀ a : Fin m → EdgeSourceProfiles,
          (ha : Packet10UniformAnnularEdgeProfiles ε R S a) →
            ∀ (L : ℝ) (hL : 1 ≤ L),
              ∀ᶠ n : ℕ in atTop,
                packet9FinitePartition D u L (n : ℤ) ≠ 0 ∧
                  packet9FiniteCumulant D u
                      (fun i ω => packet9TransportedSourceR c (a i) k ω) L n =
                    referenceLatticeHigherAnnularCutoff
                      (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one) χ
                      (L • 1) (by
                        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
                        exact mul_ne_zero
                          (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hL))) one_ne_zero)
                      (fun i ω => packet9FullWardReferenceTest D u c (a i) k ω)
                      (fun i ω => packet9FullWardReferenceTest_fourier_hasCompactSupport
                        ha D u c k i ω)
                      n ((u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))

/-- The full-Ward readout supplies the corrected cancellation interface.
The reference radius depends only on the Ward parameters and profile. -/
theorem packet9_nativeFixedPeriodCancellationAllPeriodOn_of_fullWardReadout
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hreadout : Packet9NativeFixedPeriodFullWardReadoutOn D P χ u c)
    (hsmall : ‖(u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤
      Classical.choose (packet9_cancellation_of_fullWardReadout P χ)) :
    Packet9NativeFixedPeriodCancellationAllPeriodOn D u c := by
  let ρ := Classical.choose (packet9_cancellation_of_fullWardReadout P χ)
  have hspec := Classical.choose_spec (packet9_cancellation_of_fullWardReadout P χ)
  rcases hspec with ⟨hρ, H⟩
  simp only [Packet9NativeFixedPeriodFullWardReadoutOn] at hreadout
  refine ⟨ρ, hρ, hsmall, ?_⟩
  intro m hm ε R S
  obtain ⟨k₁, hAt⟩ := hreadout m hm ε R S
  refine ⟨k₁, ?_⟩
  intro k hk a ha L hL
  have hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    exact mul_ne_zero
      (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hL))) one_ne_zero
  have he : ∀ᶠ n : ℕ in atTop,
      packet9FiniteCumulant D u
          (fun i ω => packet9TransportedSourceR c (a i) k ω) L n =
        referenceLatticeHigherAnnularCutoff
          (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one) χ (L • 1) hB
          (fun i ω => packet9FullWardReferenceTest D u c (a i) k ω)
          (fun i ω => packet9FullWardReferenceTest_fourier_hasCompactSupport
            ha D u c k i ω)
          n ((u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)) := by
    filter_upwards [hAt k hk a ha L hL] with n hn
    exact hn.2
  exact H D u (by simpa using hsmall) L hL hB m hm
    (fun i ω => packet9TransportedSourceR c (a i) k ω)
    (fun i ω => packet9FullWardReferenceTest D u c (a i) k ω)
    (fun i ω => packet9FullWardReferenceTest_fourier_hasCompactSupport ha D u c k i ω)
    (fun i ω => packet9FullWardReferenceTest_fourier_awayZero ha D u c k i ω) he

/-- The full-Ward adapter on the selected trace. The history, coupling,
and chirality transport are all read from the same selected run and density. -/
theorem packet9_nativeFixedPeriodCancellationAllPeriodOn_of_selectedTrace_fullWardReadout
    {F : TiltedIsing.Impl.RG.Weak51.Family}
    {hF : TiltedIsing.Impl.RG.Weak51.Admissible F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx)
    (J : Packet8StoppedReferenceAt A.trajectory.native
      (packet8_stoppedReference_of_packet5On P).ρ
      (packet8_stoppedReference_of_packet5On P).σ)
    (C : ℝ)
    (hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C))
    (hreadout : Packet9NativeFixedPeriodFullWardReadoutOn A.trajectory.native
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).wardParameters
        A.trajectory.quarticLimit)
      A.trajectory.native.shell.referenceLatticeProfile
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c))
    (hsmall : ‖(((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit : ℝ) : ℂ) /
        ((packet7C3Parameters A.trajectory.native).discriminant : ℂ)‖ ≤
      Classical.choose (packet9_cancellation_of_fullWardReadout
        ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).wardParameters
          A.trajectory.quarticLimit)
        A.trajectory.native.shell.referenceLatticeProfile)) :
    Packet9NativeFixedPeriodCancellationAllPeriodOn A.trajectory.native
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c) := by
  exact packet9_nativeFixedPeriodCancellationAllPeriodOn_of_fullWardReadout
    A.trajectory.native
    ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).wardParameters
      A.trajectory.quarticLimit)
    A.trajectory.native.shell.referenceLatticeProfile
    ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
      A.trajectory.quarticLimit)
    (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)
    hreadout hsmall

#print packet9WardUnit
#print packet9FullWardReferenceChart
#print packet9FullWardReferenceTest
#print Packet9NativeFixedPeriodCancellationAllPeriodOn
#print Packet9NativeFixedPeriodFullWardReadoutOn
#print packet9_nativeFixedPeriodCancellationAllPeriodOn_eventually
#print packet9_nativeFixedPeriodCancellationAllPeriodOn_of_fullWardReadout
#print packet9_nativeFixedPeriodCancellationAllPeriodOn_of_selectedTrace_fullWardReadout

end TiltedIsing.Impl.RG.Weak51
