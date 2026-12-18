-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV
public import TiltedIsing.Impl.RG.FiniteWindowJointStopReduction
import Mathlib.Tactic

/-! # The eventual-`ViaUV` tail from a joint-stop hypothesis 

Siblings of `packet9_fixedStopTail_of_regularity_and_coarseBound_eventual`
(`FiniteWindowEventualViaUV.lean`) and
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_regularity_coarse_eventual` in
which the fixed-stop hypotheses (a) `Packet9FixedStopRegularity` and (b)
`Packet9CoarseShellBound` are replaced by the single joint-stop hypothesis
`Packet9JointStopBound`: `∃ C ≥ 0`, eventually in `L`, for every `h`, eventually in `M`, the slim
regularity at the joint stop `N` and `‖comparisonShell w u F N j‖ ≤ C 2^{-j/2}` for `j ≤ N`.
Regularity at every fixed `H` and `b H = C q^H/(1-q)` follow by
`packet9_eventualFixedStop_of_jointBound`. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- The joint-stop hypothesis for the sources `J`, with `F` the bare profile
Fourier transform: some `C ≥ 0` such that, eventually in `L`, for every `h: 0 < L`, eventually
in `M`, `Packet9TelescopeRegularity` holds at the joint stop `N = jointStop ⟨D,L,h,M⟩` and the
signed comparison shells at stop `N` satisfy `‖comparisonShell w u F N j‖ ≤ C 2^{-j/2}` for all
`j ≤ N`. -/
@[expose] def Packet9JointStopBound (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (jointStop ⟨D,L,h,M⟩) ∧
      ∀ j ≤ jointStop ⟨D,L,h,M⟩,
        ‖comparisonShell ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u))
          (jointStop ⟨D,L,h,M⟩) j‖ ≤ C * (Real.sqrt 2)⁻¹ ^ j

/-- The fixed-stop tail with the eventual shell clause and the joint-stop hypothesis. Sibling of
`packet9_fixedStopTail_of_regularity_and_coarseBound_eventual`
(`FiniteWindowEventualViaUV.lean`): `hReg` and `hCoarse` are replaced by
`hJoint : Packet9JointStopBound D u J`; the conclusion is unchanged. -/
theorem packet9_fixedStopTail_of_jointStopBound_eventual
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hShellEv : ∀ j : ℕ, ViaUVEventually
      (fun L h M => gmt20MixedDerivative (shell ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
      (packet9PlaneShell D u J j))
    (hJoint : Packet9JointStopBound D u J) :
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
  have hq : (Real.sqrt 2)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨b, hbs, hH⟩ := packet9_eventualFixedStop_of_jointBound hC (by positivity) hq hb
  refine ⟨hShellEv, b, hbs, fun H => ?_⟩
  filter_upwards [hH H] with L hL h
  filter_upwards [hL h] with M hM
  exact ⟨⟨hM.1, packet9_finiteCumulant_telescope_of_telescopeRegularity ⟨D,L,h,M⟩ u _ H hM.1⟩,
    hM.2⟩

/-- The consumer of the fixed-stop tail with the joint-stop hypothesis. Sibling of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_regularity_coarse_eventual`
(`FiniteWindowEventualViaUV.lean`): in `hData` the conjuncts
`Packet9FixedStopRegularity D u J` and `∃ C L₀, Packet9CoarseShellBound D u J C L₀` are replaced
by `Packet9JointStopBound D u J`; the other hypotheses and their quantifier order are as there. -/
theorem packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStop_eventual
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
      Packet9JointStopBound D u J) :
    Packet9MatchedNativeCancellationDFIdentity D u c := by
  refine packet9MatchedNativeCancellationDFIdentity_of_ward_and_eventualWindows D u c hw hu hBall
    hWard fun m hm ε R S a ha => ?_
  obtain ⟨k₁, h⟩ := hData m hm ε R S a ha
  refine ⟨k₁, fun k hk => ?_⟩
  obtain ⟨hp, hs, hj⟩ := h k hk
  obtain ⟨hs', b, hb, ht⟩ := packet9_fixedStopTail_of_jointStopBound_eventual D u _ hs hj
  exact ⟨hp, hs', b, hb, ht⟩

end TiltedIsing.Impl.RG.Weak51
