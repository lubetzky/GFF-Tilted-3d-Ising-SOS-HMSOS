-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowJointStopEstimates
import Mathlib.Tactic

/-! # The joint-stop hypothesis at an arbitrary geometric rate 

Rate-parametric siblings of `Packet9JointStopBound`, `packet9_fixedStopTail_of_jointStopBound_eventual`,
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStop_eventual`
(`FiniteWindowEventualViaUVJoint.lean`) and of the estimates of
`FiniteWindowJointStopEstimates.lean`, with the rate `(√2)⁻¹` replaced by an arbitrary
fixed `q ∈ [0,1)`. The consumer needs only summability of `b H = C q^H/(1-q)`. At
`q = (√2)⁻¹` the new definitions are definitionally the old ones. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- The joint-stop hypothesis at the geometric rate `q`. -/
@[expose] def Packet9JointStopBoundAt (q : ℝ) (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (jointStop ⟨D,L,h,M⟩) ∧
      ∀ j ≤ jointStop ⟨D,L,h,M⟩,
        ‖comparisonShell ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u))
          (jointStop ⟨D,L,h,M⟩) j‖ ≤ C * q ^ j

/-- The tested-shell bound at the geometric rate `q`. -/
@[expose] def Packet9JointStopTestedShellBoundAt (q : ℝ) (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    ∀ j ≤ jointStop ⟨D,L,h,M⟩,
      ‖comparisonShell ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u))
        (jointStop ⟨D,L,h,M⟩) j‖ ≤ C * q ^ j

/-- At `q = (√2)⁻¹` the rate-parametric joint-stop hypothesis is `Packet9JointStopBound`. -/
theorem packet9JointStopBoundAt_sqrt_iff (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    Packet9JointStopBoundAt (Real.sqrt 2)⁻¹ D u J ↔ Packet9JointStopBound D u J := Iff.rfl

/-- At `q = (√2)⁻¹` the rate-parametric tested-shell bound is `Packet9JointStopTestedShellBound`. -/
theorem packet9JointStopTestedShellBoundAt_sqrt_iff (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    Packet9JointStopTestedShellBoundAt (Real.sqrt 2)⁻¹ D u J ↔
      Packet9JointStopTestedShellBound D u J := Iff.rfl

/-- Guards, the two vacua and the tested-shell bound at rate `q` give the joint-stop hypothesis
at rate `q`. -/
theorem packet9JointStopBoundAt_of_estimates {q : ℝ} (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J)
    (hShell : Packet9JointStopTestedShellBoundAt q D u J) :
    Packet9JointStopBoundAt q D u J := by
  obtain ⟨C, hC, hb⟩ := hShell
  refine ⟨C, hC, ?_⟩
  filter_upwards [hGuard, hVac, hTerm, hb] with L hg hv ht hbL h
  filter_upwards [hg h, hv h, ht h, hbL h] with M g v t b
  exact ⟨⟨v, g.1, g.2, t⟩, b⟩

/-- The fixed-stop tail from the joint-stop hypothesis at rate `q ∈ [0,1)`; the conclusion is that
of `packet9_fixedStopTail_of_jointStopBound_eventual`. -/
theorem packet9_fixedStopTail_of_jointStopBoundAt_eventual {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hShellEv : ∀ j : ℕ, ViaUVEventually
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j))
    (hJoint : Packet9JointStopBoundAt q D u J) :
    (∀ j : ℕ, ViaUVEventually
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j)) ∧
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        (Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) H ∧
          gmt20FiniteCutoffCumulant (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
            (u : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D u)) L (M : ℤ) =
          gmt20MixedDerivative (logRatio (W ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) 0)) +
            ∑ j ∈ Finset.range (H + 1), comparisonShell ⟨D,L,h,M⟩ u
              (packet9BareProfileFourier J (packet9InitialDensity D u)) H j) ∧
        ‖gmt20MixedDerivative (terminal ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) H)‖ ≤ b H := by
  obtain ⟨C, hC, hb⟩ := hJoint
  obtain ⟨b, hbs, hH⟩ := packet9_eventualFixedStop_of_jointBound hC hq hq1 hb
  refine ⟨hShellEv, b, hbs, fun H => ?_⟩
  filter_upwards [hH H] with L hL h
  filter_upwards [hL h] with M hM
  exact ⟨⟨hM.1, packet9_finiteCumulant_telescope_of_telescopeRegularity ⟨D,L,h,M⟩ u _ H hM.1⟩,
    hM.2⟩

/-- The consumer with the joint-stop hypothesis at an arbitrary fixed rate `q ∈ [0,1)`. Sibling of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStop_eventual`: the conjunct
`Packet9JointStopBound D u J` of `hData` is replaced by `Packet9JointStopBoundAt q D u J`. -/
theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStopAt_eventual
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hw : packet7InitialRadius D / 2 ≤ 1)
    {σ : ℝ≥0} (hu : ‖(u : ℂ)‖₊ < σ)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hWard : ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, ∀ L : ℝ, 1 ≤ L →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0))
    (hData : ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∃ k₁ : ℕ+, ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Packet9PlaneShellLimits D u J ∧
      (∀ j : ℕ, ViaUVEventually
        (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
        (packet9PlaneShell D u J j)) ∧
      Packet9JointStopBoundAt q D u J) :
    Packet9MatchedNativeCancellationDFIdentity D u c := by
  refine packet9MatchedNativeCancellationDFIdentity_of_ward_and_eventualWindows D u c hw hu hBall
    hWard fun m hm ε R S a ha => ?_
  obtain ⟨k₁, h⟩ := hData m hm ε R S a ha
  refine ⟨k₁, fun k hk => ?_⟩
  obtain ⟨hp, hs, hj⟩ := h k hk
  obtain ⟨hs', b, hb, ht⟩ :=
    packet9_fixedStopTail_of_jointStopBoundAt_eventual hq hq1 D u _ hs hj
  exact ⟨hp, hs', b, hb, ht⟩

end TiltedIsing.Impl.RG.Weak51
