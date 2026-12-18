-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodCancellation
public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn
public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
public import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
public import TiltedIsing.Impl.RG.UVProfileSampleMass
public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod

@[expose] public section

open Filter
open scoped Topology SchwartzMap NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height
open TiltedIsing.Impl.Reference

/-- The matched derivative-first infrared identity on the full annular source carrier. The
threshold `k₁` is fixed after `m, ε, R, S` and before the profile list `a`; the same `D`, `u`,
and transported Ward coefficients `c` are used throughout. This is the identity input required
by the `Packet9ReferenceNativeCancellationCoreDFTail` (Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def Packet9MatchedNativeCancellationDFIdentity
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
    ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Packet9InfraredSumDFAt D u J

/-- The matched native fixed-period cancellation supplies the eventual finite-cumulant
zero clause of the DF tail at the same `D`, `u`, and transported density coefficients. -/
theorem packet9NativeFixedPeriodCancellationOn_eventualFiniteCumulantZero
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hCancel : Packet9NativeFixedPeriodCancellationOn D u c) :
    ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∀ a : Fin m → EdgeSourceProfiles,
        Packet10UniformAnnularEdgeProfiles ε R S a →
        ∃ k₁ : ℕ+, ∀ k : ℕ+, k₁ ≤ k →
        let J := fun i ω => packet9TransportedSourceR c (a i) k ω
        ∀ᶠ L : ℝ in atTop,
          Tendsto (fun N : ℤ => packet9FiniteCumulant D u J L N) atTop (𝓝 0) := by
  intro m hm ε R S
  intro a ha
  obtain ⟨k₁, hAt⟩ := hCancel m hm ε R S a ha
  refine ⟨k₁, ?_⟩
  intro k hk
  let J := fun i ω => packet9TransportedSourceR c (a i) k ω
  filter_upwards [packet9TorusSize_eventually D] with L hL
  exact hAt k hk L hL

/-- The two clauses of the tail interface that are already supplied by the matched
DF identity input and native fixed-period cancellation. The infrared identity remains a
separate proof obligation in the first component. -/
theorem packet9ReferenceNativeCancellationCoreDFTail_of_identity_and_uniformFixedPeriod
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hIdentity : Packet9MatchedNativeCancellationDFIdentity D u c)
    (hCancel : ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
      ∀ a : Fin m → EdgeSourceProfiles,
        Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₁ ≤ k →
        let J := fun i ω => packet9TransportedSourceR c (a i) k ω
        ∀ᶠ L : ℝ in atTop,
          Tendsto (fun N : ℤ => packet9FiniteCumulant D u J L N) atTop (𝓝 0)) :
    Packet9ReferenceNativeCancellationCoreDFTail D u c := by
  intro m hm ε R S
  obtain ⟨kIdentity, hIdentityAt⟩ := hIdentity m hm ε R S
  obtain ⟨kCancel, hCancelAt⟩ := hCancel m hm ε R S
  refine ⟨max kIdentity kCancel, ?_⟩
  intro a ha k hk
  let J := fun i ω => packet9TransportedSourceR c (a i) k ω
  have hkIdentity : kIdentity ≤ k := (le_max_left _ _).trans hk
  have hkCancel : kCancel ≤ k := (le_max_right _ _).trans hk
  have hDF := hIdentityAt a ha k hkIdentity
  have hZero := hCancelAt a ha k hkCancel
  exact ⟨hDF, hZero⟩

/-- The compact supported-profile UV supplier gives the derivative-first limit field of
`Packet9InfraredSumDFAt`, once the already matched plane UV scalar limit is known. This is the
UV component of the derivative-first infrared identity (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem packet9UVDerivFirstLimit_of_supportedProfile_periodUniform
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    0 < Classical.choose (packet9UV_supportedProfile_periodUniform D ε hε hsmall) ∧
    ∀ (u : ℝ) {m : ℕ}
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ},
      Packet9FourierSupportedIn r J →
      ‖(u : ℂ)‖₊ < Classical.choose
        (packet9UV_supportedProfile_periodUniform D ε hε hsmall) →
      Packet9PlaneUVLimit D u J →
      Packet9UVDerivFirstLimit D u J ∧
        packet9PlaneUVScalarDF D u J = packet9PlaneUVScalar D u J := by
  have hChoice := Classical.choose_spec
    (packet9UV_supportedProfile_periodUniform D ε hε hsmall)
  dsimp only at hChoice
  refine ⟨hChoice.1, ?_⟩
  intro u m J r hJ hu hPlane
  have hRadius : packet7InitialRadius D / 2 = packet8UVLengthUnit D := by
    unfold packet7InitialRadius packet8UVLengthUnit
    ring
  have hUnit : 0 < packet8UVLengthUnit D := by
    unfold packet8UVLengthUnit
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hs : 0 < packet7InitialRadius D / 2 := by rw [hRadius]; exact hUnit
  have hTorus : ∀ L, packet9TorusSize D L 0 = (packet7InitialRadius D / 2) * L := by
    intro L
    rw [packet9TorusSize_zero_eq_uvTorusSize]
    unfold packet8UVTorusSize
    rw [← hRadius]
  have hFixedAt : ∀ L, 8 ≤ packet9TorusSize D L 0 →
      Tendsto (fun N : ℤ => packet9UVScalarDFAt D u J L N) atTop
        (𝓝 (packet9UVScalarAt D u J L)) := by
    intro L hL
    have hprod : 0 < (packet7InitialRadius D / 2) * L := by
      rw [← hTorus]
      exact lt_of_lt_of_le (by norm_num) hL
    have hLpos : 0 < L := (mul_pos_iff_of_pos_left hs).mp hprod
    have hscale : 1 ≤ (packet7InitialRadius D / 2) * L := by
      rw [← hTorus]
      exact le_trans (by norm_num) hL
    obtain ⟨_, hDerivative, _⟩ := hChoice.2 hLpos hscale hJ
      (packet9InitialDensity D u) (u : ℂ) hu
    change Tendsto
      (fun N : ℤ => gmt20MixedDerivative
        (packet8UVScalarN D (u : ℂ)
          (packet9BareProfileFourier J (packet9InitialDensity D u)) L N)) atTop
      (𝓝 (gmt20MixedDerivative
        (gmt20SignedUVScalar (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (u : ℂ)
          (packet9BareProfileFourier J (packet9InitialDensity D u)) L)))
    exact hDerivative
  have hFixed : ∀ L, 8 ≤ packet9TorusSize D L 0 →
      ∃ K : ℂ, Tendsto (fun N : ℤ => packet9UVScalarDFAt D u J L N) atTop (𝓝 K) := by
    intro L hL
    exact ⟨packet9UVScalarAt D u J L, hFixedAt L hL⟩
  have hEq : packet9UVScalarDFLim D u J =ᶠ[atTop] packet9UVScalarAt D u J := by
    filter_upwards [packet9TorusSize_eventually D] with L hL
    exact (hFixedAt L hL).limUnder_eq
  have hPlaneDF : Tendsto (fun L : ℝ => packet9UVScalarDFLim D u J L) atTop
      (𝓝 (packet9PlaneUVScalar D u J)) := hPlane.congr' hEq.symm
  have hValue : packet9PlaneUVScalarDF D u J = packet9PlaneUVScalar D u J :=
    hPlaneDF.limUnder_eq
  have hPlaneDF' : Tendsto (fun L : ℝ => packet9UVScalarDFLim D u J L) atTop
      (𝓝 (packet9PlaneUVScalarDF D u J)) := by
    rw [hValue]
    exact hPlaneDF
  exact ⟨⟨hFixed, hPlaneDF'⟩, hValue⟩

/-- The same compact UV bound gives the derivative-first limit on the actual reflected
annular transport `packet9TransportedSourceR c a k`. The values `D,u,c` remain fixed across the
source family, as required by the matched native reference route (Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem packet9UVDerivFirstLimit_of_transportedAnnularProfiles
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    {m : ℕ} (a : Fin m → EdgeSourceProfiles) {R : ℝ} {S : ℕ × ℕ → ℝ}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hCoupling : ‖(u : ℂ)‖₊ <
      (Classical.choose (packet9UV_supportedProfile_periodUniform D ε hε hsmall)))
    (hPlane : Packet9PlaneUVLimit D u
      (fun i ω => packet9TransportedSourceR c (a i) k ω)) :
    Packet9UVDerivFirstLimit D u
      (fun i ω => packet9TransportedSourceR c (a i) k ω) ∧
      packet9PlaneUVScalarDF D u (fun i ω => packet9TransportedSourceR c (a i) k ω) =
        packet9PlaneUVScalar D u (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
  obtain ⟨hRuv, hSupported⟩ :=
    packet9UVDerivFirstLimit_of_supportedProfile_periodUniform D ε hε hsmall
  let r : ℝ := (R + 1) / ((k : ℕ) : ℝ)
  have hkpos : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hkne : ((k : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
  have hr : R < ((k : ℕ) : ℝ) * r := by
    dsimp [r]
    rw [mul_div_cancel₀ _ hkne]
    linarith
  have hSupport : Packet9FourierSupportedIn r
      (fun i ω => packet9TransportedSourceR c (a i) k ω) :=
    packet9TransportedSourceR_supported_of_lt ha c k hr
  exact hSupported u (J := fun i ω => packet9TransportedSourceR c (a i) k ω)
    (r := r) hSupport hCoupling hPlane

/-- A standard ultraviolet-complete infrared identity becomes the derivative-first identity
once the supported-profile derivative interchange is available. The only changed term is the
plane UV scalar, whose equality is proved by the same fixed-`L` limit argument (Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem packet9InfraredSumDFAt_of_supportedProfile_and_standard
    (D : AdaptedInfraredCutoffData) (u : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ}
    (hSupport : Packet9FourierSupportedIn r J)
    (hCoupling : ‖(u : ℂ)‖₊ <
      Classical.choose (packet9UV_supportedProfile_periodUniform D ε hε hsmall))
    (hStandard : Packet9InfraredSumAt D u J) :
    Packet9InfraredSumDFAt D u J := by
  rcases hStandard with ⟨_, hUVFirst, hShells, hPlaneUV, hIdentity⟩
  have hBridge :=
    packet9UVDerivFirstLimit_of_supportedProfile_periodUniform D ε hε hsmall
  have hSupported := hBridge.2
  obtain ⟨hDerivativeFirst, hPlaneValue⟩ :=
    hSupported u (J := J) (r := r) hSupport hCoupling hPlaneUV
  refine ⟨hUVFirst, hDerivativeFirst, hShells, hIdentity.1, ?_⟩
  change Tendsto (packet9UVFirstCumulant D u J) atTop
    (𝓝 (packet9PlaneUVScalarDF D u J + ∑' j, packet9PlaneShell D u J j))
  rw [hPlaneValue]
  exact hIdentity.2

/-- The preceding conversion applies on the matched reflected annular list, retaining its native
`D,u,c` and annular profile data. This is the DF identity adapter for the matched values,
conditional on the finite-history route supplying the standard identity. -/
theorem packet9InfraredSumDFAt_of_standard_transportedAnnular
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    {m : ℕ} (a : Fin m → EdgeSourceProfiles) {R : ℝ} {S : ℕ × ℕ → ℝ}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hCoupling : ‖(u : ℂ)‖₊ <
      Classical.choose (packet9UV_supportedProfile_periodUniform D ε hε hsmall))
    (hStandard : Packet9InfraredSumAt D u
      (fun i ω => packet9TransportedSourceR c (a i) k ω)) :
    Packet9InfraredSumDFAt D u
      (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
  let r : ℝ := (R + 1) / ((k : ℕ) : ℝ)
  have hkpos : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hkne : ((k : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
  have hr : R < ((k : ℕ) : ℝ) * r := by
    dsimp [r]
    rw [mul_div_cancel₀ _ hkne]
    linarith
  have hSupport : Packet9FourierSupportedIn r
      (fun i ω => packet9TransportedSourceR c (a i) k ω) :=
    packet9TransportedSourceR_supported_of_lt ha c k hr
  exact packet9InfraredSumDFAt_of_supportedProfile_and_standard D u ε hε hsmall
    (J := fun i ω => packet9TransportedSourceR c (a i) k ω) (r := r)
    hSupport hCoupling hStandard

end TiltedIsing.Impl.RG.Weak51
