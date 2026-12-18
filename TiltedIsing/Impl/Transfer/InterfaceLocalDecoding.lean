-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderCovariance
public import TiltedIsing.Impl.Transfer.InterfaceDecoderFiniteVolumeLimit
public import TiltedIsing.Impl.Transfer.InterfaceDecoderLimitClauses

/-! # Local decoding before physical reconstruction

The decoder of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] from the sorting and
phase-path conclusions of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. All clauses here refer to the actual
encoder and its decoder `interfaceDecode`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

/-- The local decoder data used as input to physical reconstruction. -/
structure InterfaceLocalDecoderData
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (Q : ℕ+ → Measure InterfacePhysicalHistory)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop where
  measurable : Measurable interfaceDecode
  rooted : ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
    interfaceJointHorizontalFace), InterfacePhysicalHistoryRooted (interfaceDecode x)
  localDetermination : InterfaceDecoderLocalDetermination μJ interfaceDecode
  covariance : InterfaceDecoderTranslationCovariant μJ interfaceDecode
  referenceSurface : InterfaceDecoderReferenceSurface μJ interfaceDecode
  finiteVolume : InterfaceDecoderFiniteVolumeAgreement P Q interfaceDecode

/-- The local-decoding step for the actual finite-volume joint laws in the
large-temperature-parameter regime (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def InterfaceLocalDecodingStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceLocalDecoderData (interfaceJointLaw U β θ₁ θ₂ Θ)
          (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) μJ

/-- Assemble the proved local-decoding clauses at the actual joint limit. -/
theorem interfaceLocalDecoding_of_jointLimit : InterfaceLocalDecodingStatement := by
  intro C₀ U K hK
  obtain ⟨βLocal, hLocal⟩ := interfaceDecoderLocalDetermination_of_limit U
  obtain ⟨βCov, hCov⟩ := interfaceDecoderCovariance_of_limit U
  obtain ⟨βRef, hRef⟩ := interfaceDecoderReferenceSurface_of_limit U
  obtain ⟨βFinite, hFinite⟩ := interfaceDecoderFiniteVolumeAgreement_of_limit U
  let β₀ : ℝ := max 1 (max (max βLocal βCov) (max βRef βFinite))
  refine ⟨β₀, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ μJ hconv hmix hplanar
  have hThreshold : max (max βLocal βCov) (max βRef βFinite) ≤ β :=
    (le_max_right _ _).trans hβ
  have hLocalBeta : βLocal ≤ β :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hThreshold)
  have hCovBeta : βCov ≤ β :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hThreshold)
  have hRefBeta : βRef ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hThreshold)
  have hFiniteBeta : βFinite ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hThreshold)
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ hθ
  obtain ⟨href, hroot⟩ :=
    hRef β hRefBeta θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hmix
  exact ⟨measurable_interfaceDecode, hroot,
    hLocal β hLocalBeta θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hmix,
    hCov β hCovBeta θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hmix, href,
    hFinite β hFiniteBeta θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hmix hplanar⟩

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], with the ordering. Lean statement:

```lean
theorem interfaceLocalDecoding_of_jointLimit: InterfaceLocalDecodingStatement
```

* The perturbation and compact positive slope set are fixed before the large
 `β` threshold, slopes and approximating winding sequence.
* The limit premises are the local convergence of the actual `interfaceJointLaw`,
 stationary mixing and almost sure finite planar groups.
* `InterfaceLocalDecoderData` fixes the actual decoder and records measurability,
 the common lift, almost sure finite local determination, physical rerooting
 covariance, the base reference surface and agreement with the actual
 finite-volume physical histories.
* Sorting identities and phase paths are downstream.
-/

end TiltedIsing.Impl.Transfer
end
